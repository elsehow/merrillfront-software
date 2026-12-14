"""The two exit doors, priced: leave Canada, or renounce the US.

They are not symmetric, and the asymmetry is the whole point.

**Leave Canada** — ITA 128.1(4)(b) deems a disposition of most property
at fair market value on the day residence ends. Canada taxes the gain on
its OWN measure: CAD ACB pools seeded by the 2022 deemed acquisition,
inclusion rate applied, then the CRA net-capital-loss balance. The US
does not recognize the deemed sale, so there is no foreign tax credit
against it and no step-up in US basis. The bill is Canadian and it stands
alone. (Treaty Art. XIII(7) lets the taxpayer elect a matching US
disposition, which makes a credit possible. Not modelled — it is a
decision, not a default.)

**Renounce the US** — IRC 877A(a) marks worldwide property to market the
day before expatriation, for a covered expatriate. Gains and losses net,
an indexed exclusion comes off the gains pro rata, and what remains is
taxed at ordinary/long-term rates by character. Canada does not recognize
THAT deemed sale either, so no Canadian credit and no CAD ACB step-up.

Both figures are INCREMENTAL: the tax in the exit year minus the tax the
same year would have carried anyway. Both cover the brokerage book only.
Retirement accounts, deferred compensation, private company shares and
the renunciation fee itself sit outside and are not counted here.
"""

from dataclasses import dataclass
from datetime import date
from decimal import Decimal

from .consolidation import bucket_pnl
from .merrillfront_tax import engine_year, assess_year


@dataclass(frozen=True)
class ExitScenarios:
    """What each exit door costs, at today's prices."""

    # --- Leave Canada: ITA 128.1(4) deemed disposition -----------------
    ca_departure_tax_cad: Decimal
    ca_departure_tax_usd: Decimal
    ca_deemed_gain_cad: Decimal      # gross, the whole book plus YTD
    ca_taxable_gain_cad: Decimal     # after inclusion AND the loss bank
    ca_bank_remaining_cad: Decimal   # allowable basis
    ca_bank_after_cad: Decimal

    # --- Renounce the US: IRC 877A mark-to-market ----------------------
    us_expatriation_tax_usd: Decimal
    us_net_builtin_gain_usd: Decimal
    us_exclusion_applied_usd: Decimal
    us_taxable_st_usd: Decimal
    us_taxable_lt_usd: Decimal
    us_niit_usd: Decimal

    fx_usd_cad: Decimal


def compute_exit_scenarios(
    profile,               # PortfolioTaxProfile
    lots,                  # portfolio.lots
    ytd,                   # YtdTaxPosition
    unrealized,            # ca_ledger.UnrealizedPosition
    ca_ytd_gain_cad: Decimal,
    bank_remaining_cad: Decimal,
    projected_dividends_usd: Decimal,
    fx_usd_cad: Decimal,
    as_of: date,
    *,
    carryforward_st: Decimal = Decimal("0"),
    carryforward_lt: Decimal = Decimal("0"),
    qualified_dividends_amount: Decimal | None = None,
    ca_exempt_gain_cad: Decimal = Decimal("0"),
    capital_gain_distributions: Decimal = Decimal("0"),
) -> ExitScenarios:
    """Price both exits. ``bank_remaining_cad`` is allowable basis."""

    if profile.us_877a_exclusion_year is not None and profile.us_877a_exclusion_year != as_of.year:
        raise ValueError('Update the indexed US expatriation exclusion for the scenario year')

    # ── Leave Canada ────────────────────────────────────────────────
    # Everything is deemed sold, so gains AND losses are realized: the
    # netted figure is the right base, not the gainers-only bound.
    deemed = ca_ytd_gain_cad + unrealized.ca_net_cad - ca_exempt_gain_cad
    div_cad = projected_dividends_usd * fx_usd_cad
    if fx_usd_cad <= 0 or min(bank_remaining_cad, carryforward_st, carryforward_lt,
                              projected_dividends_usd, capital_gain_distributions) < 0:
        raise ValueError('Invalid FX, loss bank, carryforward or distributions')
    if capital_gain_distributions > projected_dividends_usd:
        raise ValueError('Capital gain distributions exceed total distributions')
    dividends = projected_dividends_usd - capital_gain_distributions
    qualified = ((dividends if profile.qualified_dividends else Decimal(0))
                 if qualified_dividends_amount is None else qualified_dividends_amount)
    if not Decimal(0) <= qualified <= dividends:
        raise ValueError('Qualified dividends must be between zero and total distributions')

    def annual_request(st_amount, lt_amount, ca_gain):
        return engine_year(
            profile, year=as_of.year, fx_cad_per_usd=fx_usd_cad,
            us_st=st_amount, us_lt=lt_amount + capital_gain_distributions,
            us_dividends=dividends, us_qualified=qualified,
            us_carry=(carryforward_st, carryforward_lt),
            ca_gain=ca_gain, ca_distributions_cad=div_cad, ca_bank=bank_remaining_cad)

    baseline = annual_request(ytd.net_st, ytd.net_lt, ca_ytd_gain_cad)
    base, _ = assess_year(baseline)
    departure, _ = assess_year(annual_request(ytd.net_st, ytd.net_lt, deemed))
    go = departure['canada'][0]
    stay = base['canada'][0]
    # Departure treats minimum-tax excess as a cost: the emigrant has little
    # later Part I tax against which to recover it. The engine includes it.
    ca_tax_cad = go['before_credits'] - stay['before_credits']

    # ── Renounce the US ─────────────────────────────────────────────
    u = bucket_pnl(lots, pnl_attr="unrealized_pnl", as_of=as_of)
    # The native scenario operation shares the existing §877A exclusion
    # allocation assumption, then assesses the resulting annual return.
    # No search graph supplies a scenario input or a reported figure.
    exit_year, _ = assess_year({
        'operation': 'expatriation_year',
        'trial': {k: v for k, v in baseline.items() if k != 'operation'},
        'disposition': {'st_gains': u.st_gains, 'lt_gains': u.lt_gains,
                        'st_losses': abs(u.st_losses), 'lt_losses': abs(u.lt_losses),
                        'exclusion': profile.us_877a_exclusion},
    })
    exclusion = exit_year['expatriation']['exclusion']
    st, lt = exit_year['us_taxable_st'], exit_year['us_taxable_lt']
    niit = exit_year['us_niit'] - base['us_niit']

    return ExitScenarios(
        ca_departure_tax_cad=ca_tax_cad,
        ca_departure_tax_usd=ca_tax_cad / fx_usd_cad,
        ca_deemed_gain_cad=deemed,
        ca_taxable_gain_cad=go['taxable_gain'],
        ca_bank_remaining_cad=bank_remaining_cad,
        ca_bank_after_cad=go['losses'],
        us_expatriation_tax_usd=exit_year['us_before_credits'] - base['us_before_credits'],
        us_net_builtin_gain_usd=u.net_total,
        us_exclusion_applied_usd=exclusion,
        us_taxable_st_usd=st,
        us_taxable_lt_usd=lt,
        us_niit_usd=niit,
        fx_usd_cad=fx_usd_cad,
    )
