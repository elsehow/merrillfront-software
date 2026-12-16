"""Canadian plan accounting on native CAD pools and an allowable loss bank.

Runtime basis and uncertain YTD values come from merrillfront. The optimizer
prices a separate Canadian ledger in joint_tax.py; this module supplies the
plan and liquidation breakdown. Assessed years are not debited again.
"""

from dataclasses import dataclass
from datetime import date
from decimal import Decimal


@dataclass(frozen=True)
class CanadianLedger:
    """CA-side accounting for one trade plan (all figures CAD)."""

    # SCALES DIFFER, on purpose. Gain figures are GROSS CAD, the scale the
    # planner speaks. Bank figures are ALLOWABLE CAD, the scale the CRA
    # notice states — half a gross gain at a 50% inclusion rate. Never
    # subtract one from the other directly; convert with
    # canadian_tax.taxable_capital_gain first.
    plan_gain_cad: float        # gross CA gain the plan's sells realize
    bank_total_cad: float       # allowable balance per the CRA notice
    bank_remaining_cad: float   # allowable, after every replayed year
    bank_after_plan_cad: float  # allowable, after this plan too
    taxable_cad: float          # gross gain the bank cannot shelter
    worst_case_gain_cad: float  # sell every gaining position today
    # How much of a TOTAL liquidation the bank could no longer shelter
    # (max(0, worst_case - remaining)); informational — a sequencing
    # question for the endgame, not a property of this plan.
    unsheltered_liquidation_cad: float
    per_symbol: tuple[tuple[str, float], ...]  # top plan CA gains, desc
    warnings: tuple[str, ...]


@dataclass(frozen=True)
class UnrealizedPosition:
    """The whole book's unrealized gains on BOTH ledgers, as of today.

    The same positions, two measures: the US sees USD lot basis with
    ST/LT character; Canada sees CAD ACB pools (deemed 2022 FMV bases,
    contemporaneous FX). They diverge by years of appreciation and the
    USD/CAD move — this is the expatriation-scenario number, not a
    restatement of the US figure.
    """

    us_st_usd: Decimal   # unrealized short-term (held one year or less), net
    us_lt_usd: Decimal   # unrealized long-term, net
    ca_net_cad: Decimal  # net CAD ACB gain if everything sold today


def _marked_canadian_gains(market_values, quantities, pools, fx, *, require_pool):
    """Value held positions, retaining the legacy diagnostic for pool gaps."""
    from .canadian_tax import project_canadian_gains

    covered = []
    gains = {}
    for symbol, market_value in market_values.items():
        pool = pools.get(symbol)
        if pool is None or pool.total_shares <= 0:
            if require_pool:
                raise ValueError(f"Canadian ACB pool unavailable for held symbol {symbol}")
            continue
        quantity = quantities[symbol]
        if quantity > pool.total_shares:
            # A historical pool may not reconcile to today's positions.
            # This diagnostic marks the full holding at its observed unit
            # basis, without asserting custody or disposing unsupported shares.
            gains[symbol] = market_value * fx - quantity * pool.per_share
        else:
            covered.append((symbol, quantity, market_value))
    details, _ = project_canadian_gains(covered, pools, fx)
    gains.update((detail.symbol, detail.cad_gain) for detail in details)
    return (gains[symbol] for symbol in market_values if symbol in gains)


def unrealized_position(
    current_lots,
    replay,          # canadian_tax.ExactReplayResult
    fx_today: Decimal,
    as_of: date,
) -> UnrealizedPosition:
    """Mark the whole book against both ledgers at current prices.

    CA side nets losers against gainers (a full liquidation realizes
    both) — unlike ``worst_case_gain_cad``, which sells only gainers.
    A missing held-symbol pool makes the Canadian assessment unavailable.
    """
    from .acb_reset import _canon

    us_st = us_lt = Decimal("0")
    mv_by_canon: dict[str, Decimal] = {}
    qty_by_canon: dict[str, Decimal] = {}
    for lot in current_lots:
        pnl = lot.quantity * lot.market_price - lot.cost_basis
        if lot.is_long_term(as_of):
            us_lt += pnl
        else:
            us_st += pnl
        c = _canon(lot.symbol)
        mv_by_canon[c] = mv_by_canon.get(c, Decimal("0")) + (
            lot.quantity * lot.market_price)
        qty_by_canon[c] = qty_by_canon.get(c, Decimal("0")) + lot.quantity

    ca_net = sum(_marked_canadian_gains(
        mv_by_canon, qty_by_canon, replay.pools, fx_today, require_pool=True,
    ), Decimal(0))

    return UnrealizedPosition(us_st_usd=us_st, us_lt_usd=us_lt,
                              ca_net_cad=ca_net)


def bank_before_year(bank: Decimal, replay, year: int, assessed_through: int | None) -> Decimal:
    """An assessed balance already contains activity through its tax year."""
    from .merrillfront_tax import canadian_bank
    if assessed_through is None and bank > 0:
        raise ValueError("Canadian loss-bank assessment year is missing")
    for y in sorted(replay.yearly):
        if (assessed_through or 0) < y < year:
            bank = canadian_bank(replay.net_for_year(y), bank)['bank']
    return bank


def assess_canadian_ledger(
    proposed_sells,  # iterable of (symbol, qty Decimal, usd_mv Decimal)
    replay,          # canadian_tax.ExactReplayResult
    current_lots,    # portfolio.lots (for the worst-case bound)
    fx_today: Decimal,
    bank_total_cad: Decimal,
    *,
    assessed_through: int | None = 0,
    as_of: date | None = None,
) -> CanadianLedger:
    """Net current-year gains and losses, then apply the prior-year bank.

    Positive current-year gains consume allowable losses at 50% inclusion;
    net losses add a projected carryforward, subject to household review.
    """
    from .acb_reset import _canon
    from .canadian_tax import project_canadian_gains, unsheltered_gross_gain

    sells = [(_canon(sym), qty, mv) for sym, qty, mv in proposed_sells]
    details, plan_gain = project_canadian_gains(sells, replay.pools, fx_today)

    # bank_total_cad is allowable-basis (the CRA notice figure), so every
    # comparison against it converts the gross gain first. plan_gain,
    # worst_case and the reported taxable/unsheltered figures stay GROSS,
    # which is the scale the rest of the planner speaks.
    from . import clock
    year = (as_of or clock.today()).year
    bank_start = bank_before_year(bank_total_cad, replay, year, assessed_through)
    ytd_gain = replay.net_for_year(year)
    from .merrillfront_tax import canadian_bank
    bank_remaining = canadian_bank(ytd_gain, bank_start)["bank"]
    taxable = (unsheltered_gross_gain(ytd_gain + plan_gain, bank_start)
               - unsheltered_gross_gain(ytd_gain, bank_start))
    # Worst case: liquidate every position at current prices; only
    # gaining pools count (losers need not be sold). This legacy diagnostic
    # uses per-share pool cost times held shares; it does not establish
    # that the supplied book and historical pools reconcile.
    mv_by_canon: dict[str, Decimal] = {}
    qty_by_canon: dict[str, Decimal] = {}
    for lot in current_lots:
        c = _canon(lot.symbol)
        mv_by_canon[c] = mv_by_canon.get(c, Decimal("0")) + (
            lot.quantity * lot.market_price)
        qty_by_canon[c] = qty_by_canon.get(c, Decimal("0")) + lot.quantity
    worst_case = sum((max(Decimal(0), gain) for gain in _marked_canadian_gains(
        mv_by_canon, qty_by_canon, replay.pools, fx_today, require_pool=False,
    )), Decimal(0))

    warnings = []
    if taxable > 0:
        warnings.append(f"Plan increases unsheltered Canadian gains by {float(taxable):,.0f} CAD gross. Before-credit tax is priced separately from US tax.")
    per_symbol = tuple(
        (d.symbol, float(d.cad_gain))
        for d in sorted(details, key=lambda d: -d.cad_gain)
        if d.cad_gain != 0
    )
    return CanadianLedger(
        plan_gain_cad=float(plan_gain),
        bank_total_cad=float(bank_total_cad),
        bank_remaining_cad=float(bank_remaining),
        bank_after_plan_cad=float(
            canadian_bank(ytd_gain + plan_gain, bank_start)["bank"]),
        taxable_cad=float(taxable),
        worst_case_gain_cad=float(worst_case),
        unsheltered_liquidation_cad=float(
            unsheltered_gross_gain(worst_case, bank_remaining)),
        per_symbol=per_symbol,
        warnings=tuple(warnings),
    )
