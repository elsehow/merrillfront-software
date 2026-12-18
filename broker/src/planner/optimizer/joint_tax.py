"""Separate US and Canadian ledgers on one set of sale decisions.

The model prices a before-credit planning scenario: US character netting and
annual brackets, NIIT and the ordinary loss deduction, and Canada on native CAD
pools with an allowable-basis bank, each country keeping its unused loss assets.

Every figure this module reports is the proved engine's dry run of the year
with the plan's trades (``assess``): each country's tax before
credits, the losses each carries out, and the household's tax once the two
countries have credited each other. No blended jurisdiction rate or invented FTC.
"""
from dataclasses import dataclass
from decimal import Decimal


from ..tax import PortfolioTaxProfile


@dataclass(frozen=True)
class JointTaxModel:
    profile: PortfolioTaxProfile
    starting_st: float  # signed YTD less ST carryforward
    starting_lt: float
    dividends: float
    qualified: float
    ca_ytd: float
    ca_bank: float  # allowable CAD
    fx: float  # CAD per USD
    ca_gain_per_lot: dict[int, float]  # full-lot native gain at snapshot mark
    ca_gain_low_per_lot: dict[int, float]
    ca_gain_high_per_lot: dict[int, float]
    ca_ytd_low: float
    ca_ytd_high: float
    provenance: str
    ca_distributions_usd: float | None = None
    carryforward_st: float = 0.0  # US losses carried in, netted into starting_st/lt for the graph
    carryforward_lt: float = 0.0
    broker_interest_usd: Decimal = Decimal(0)
    native_cad_basis: dict[int, tuple[Decimal, Decimal, Decimal]] | None = None
    native_cad_per_usd: Decimal | None = None

    def year(self, st, lt, ca_gain):
        """The proved engine's request for the year with these sales: the
        year's gains as realized, and the US losses carried in apart."""
        from ..merrillfront_tax import engine_year
        interest = self.broker_interest_usd
        if not interest.is_finite() or interest < 0:
            raise ValueError('Broker net interest expense requires separate tax evidence.')
        distributions = self.dividends if self.ca_distributions_usd is None else self.ca_distributions_usd
        fx = self.native_cad_per_usd if self.native_cad_per_usd is not None else Decimal(str(self.fx))
        def total(*amounts):
            return sum((Decimal(str(amount)) for amount in amounts), Decimal(0))

        request = engine_year(
            self.profile, fx_cad_per_usd=fx,
            us_st=total(self.starting_st, self.carryforward_st, st),
            us_lt=total(self.starting_lt, self.carryforward_lt, lt),
            us_dividends=self.dividends, us_qualified=self.qualified,
            ca_gain=total(self.ca_ytd, ca_gain),
            ca_distributions_cad=Decimal(str(distributions)) * fx,
            us_carry=(self.carryforward_st, self.carryforward_lt), ca_bank=self.ca_bank)
        if interest:
            owner = request['people'][0]
            owner['us'].append(['OrdinaryInterest', interest])
            owner['canada'].append(['OrdinaryInterest', interest * fx])
        return request

    def assess(self, st, lt, ca_gain):
        """The proved engine's year with these sales: the US tax before
        credits and the losses it carries out; the owner's Canadian tax before
        credits and net capital loss carried out; and the household's tax in
        both countries after credits, in US dollars."""
        from ..merrillfront_tax import assess_year
        r, audit = assess_year(self.year(st, lt, ca_gain))
        owner = r['canada'][0]
        return {'us_tax': float(r['us_before_credits']),
                'carryforward_st': float(r['us_losses'][0]), 'carryforward_lt': float(r['us_losses'][1]),
                'ca_tax_cad': float(owner['before_credits']), 'ca_bank': float(owner['losses']),
                'household_tax': float(r['tax'])}, audit

def native_costs(shared):
    """Each lot's CAD cost as (reference, high, low): the order of the Canadian gain estimates."""
    return {i: (value, high, low) for i, (_, low, value, high) in enumerate(shared.lot_costs)}


def load_joint_tax(portfolio, config, profile, dividends, qualified, ytd, capital_gain_distributions=0):
    from ..facts import active_export_pair, export_fx_cad_usd
    from ..shared_basis import load_shared_basis
    from ..ca_ledger import bank_before_year
    from .. import clock
    facts = config.facts
    if facts is None:
        return None
    # Dated Cash Report interest is ordinary investment income, not a dividend
    # or a second capital gain. Do not project additional interest from it.
    dividends = Decimal(str(dividends))
    if profile.brackets_year != clock.today().year:
        from ..facts import FactsUnavailable
        raise FactsUnavailable('Update statutory tax tables in merrillfront for the planning year')
    positions, _ = active_export_pair(facts)
    shared = load_shared_basis(facts, positions, portfolio.lots)
    fx = Decimal(1) / export_fx_cad_usd(positions)
    native_basis = native_costs(shared)
    gains = [{i: float(lot.market_value * fx - native_basis[i][scenario])
              for i, lot in enumerate(portfolio.lots)} for scenario in range(3)]
    bank = bank_before_year(config.canada_net_capital_loss_cad, shared, clock.today().year, config.canada_loss_bank_as_of_year)
    return JointTaxModel(profile, float(ytd.net_st - config.loss_carryforward_st),
                         float(ytd.net_lt - config.loss_carryforward_lt) + float(capital_gain_distributions), float(dividends), float(qualified),
                         float(shared.net_for_year(clock.today().year)), float(bank), float(fx),
                         *gains, float(shared.ytd_low), float(shared.ytd_high),
                         f'Provisional native CAD basis from {shared.source}, as of {shared.as_of}. '
                         'US and Canadian tax are before credits; loss benefits assume no household wash or superficial losses.',
                         float(dividends) + float(capital_gain_distributions),
                         float(config.loss_carryforward_st), float(config.loss_carryforward_lt),
                         portfolio.broker_interest_ytd, native_cad_basis=native_basis, native_cad_per_usd=fx)


def _verified_joint_plan(model, plan, portfolio):
    from .composition import _digest
    from .verify import _tax_context
    from ..merrillfront_tax import _wire

    receipt = plan.verification_receipt
    expected = _digest(_wire(_tax_context(model, portfolio, [b.symbol for b in plan.buys])))
    tax = receipt.get('tax')
    if tax is None or receipt.get('tax_context_sha256') != expected:
        raise ValueError('The rounded annual assessment is missing or its source tax evidence changed')

    def compact(trial):
        return {'us_tax': float(trial['us_before_credits']),
                'carryforward_st': float(trial['us_losses'][0]),
                'carryforward_lt': float(trial['us_losses'][1]),
                'ca_tax_cad': float(trial['canada'][tax['tax_owner_index']]['before_credits']),
                'ca_bank': float(trial['canada'][tax['tax_owner_index']]['losses']),
                'household_tax': float(trial['tax'])}

    scenarios = {}
    for name in ('low', 'reference', 'high'):
        scenario = tax[name]
        before, after = compact(scenario['before']), compact(scenario['after'])
        gain = float(scenario['sale_gain_cad'])
        scenarios[name] = {
            'plan_gain_cad': gain,
            'ytd_gain_cad': {'low': model.ca_ytd_low, 'reference': model.ca_ytd, 'high': model.ca_ytd_high}[name],
            'ca_incremental_tax_cad': after['ca_tax_cad'] - before['ca_tax_cad'],
            'ca_bank_after_cad': after['ca_bank'],
        }
    reference = tax['reference']
    before, after = compact(reference['before']), compact(reference['after'])
    audit = dict(engine='merrillfront-rebalance', schema_version=1, scope='proved_engine_year',
                 input_sha256=receipt['request_sha256'])
    return {'us_incremental_tax_usd': float(reference['incremental_us_tax_before_credits_usd']),
            'us_carryforward_st': after['carryforward_st'], 'us_carryforward_lt': after['carryforward_lt'],
            'us_carryforward_st_before': before['carryforward_st'], 'us_carryforward_lt_before': before['carryforward_lt'],
            'ca': scenarios, 'provenance': tax['provenance'],
            'engine_receipt': {'before': audit, 'after': audit},
            'combined_household_tax': float(reference['incremental_household_tax_usd'])}


def assess_joint_plan(model, plan, portfolio):
    """Read the rounded assessment or assess an unrounded planning scenario."""
    if getattr(plan, "verification_receipt", None):
        return _verified_joint_plan(model, plan, portfolio)
    from dataclasses import replace
    st = lt = ca = low = high = 0.0
    for sell in plan.sells:
        lot = portfolio.lots[sell.lot_idx]
        fraction = sell.quantity / float(lot.quantity)
        gain = float(lot.unrealized_pnl) * fraction
        if lot.is_long_term():
            lt += gain
        else:
            st += gain
        ca += model.ca_gain_per_lot[sell.lot_idx] * fraction
        low += model.ca_gain_low_per_lot[sell.lot_idx] * fraction
        high += model.ca_gain_high_per_lot[sell.lot_idx] * fraction
    before, before_receipt = model.assess(0.0, 0.0, 0.0)
    after, after_receipt = model.assess(st, lt, ca)
    scenarios = {}
    # Correlated endpoints are a sensitivity envelope, not a confidence interval.
    for name, gain, ytd in [('low', low, model.ca_ytd_low), ('reference', ca, model.ca_ytd), ('high', high, model.ca_ytd_high)]:
        scenario = replace(model, ca_ytd=ytd)
        a, _ = scenario.assess(st, lt, gain)
        b, _ = scenario.assess(0.0, 0.0, 0.0)
        scenarios[name] = {'plan_gain_cad': gain, 'ytd_gain_cad': ytd,
                           'ca_incremental_tax_cad': a['ca_tax_cad'] - b['ca_tax_cad'],
                           'ca_bank_after_cad': a['ca_bank']}
    return {'us_incremental_tax_usd': after['us_tax'] - before['us_tax'],
            'us_carryforward_st': after['carryforward_st'], 'us_carryforward_lt': after['carryforward_lt'],
            'us_carryforward_st_before': before['carryforward_st'], 'us_carryforward_lt_before': before['carryforward_lt'],
            'ca': scenarios, 'provenance': model.provenance,
            'engine_receipt': {'before': before_receipt, 'after': after_receipt},
            # Both countries once each has credited the other (treaty Art. XXIV), USD.
            'combined_household_tax': after['household_tax'] - before['household_tax']}
