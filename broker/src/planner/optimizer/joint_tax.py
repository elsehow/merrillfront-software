"""Separate US and Canadian ledgers on one set of sale decisions.

The search objective is a before-credit planning scenario over Rust's
piecewise-linear graph of the year (``accounts``, ``value``): US character
netting and annual brackets, NIIT and the ordinary loss deduction, and Canada
on native CAD pools with an allowable-basis bank, each country keeping its
unused loss assets. The graph is an approximation the MILP needs and is used
only to search (``tax::bridge`` says where it departs from the engine).

Every figure this module reports is the proved engine's dry run of the year
with the plan's trades (``assess``, ``priced``): each country's tax before
credits, the losses each carries out, and the household's tax once the two
countries have credited each other. No blended jurisdiction rate or invented FTC.
"""
from dataclasses import dataclass
from decimal import Decimal


from ..tax import PortfolioTaxProfile
from .types import _Rates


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
    future_loss_uses: tuple[tuple[float, float, float], ...] = ()  # US gross, CA allowable, years
    carryforward_st: float = 0.0  # US losses carried in, netted into starting_st/lt for the graph
    carryforward_lt: float = 0.0
    broker_interest_usd: Decimal = Decimal(0)
    native_cad_basis: dict[int, tuple[Decimal, Decimal, Decimal]] | None = None
    native_cad_per_usd: Decimal | None = None

    def inputs(self, st, lt, ca_gain):
        p = self.profile
        salary = float(p.canada_salary_cad if p.canada_salary_cad is not None else p.canada_salary * Decimal(str(self.fx)))
        interest = float(self.broker_interest_usd)
        ca_distributions = self.dividends if self.ca_distributions_usd is None else self.ca_distributions_usd
        return {
            'salary': float(p.expected_salary), 'distributions': self.dividends + interest, 'qualified': self.qualified,
            'st': self.starting_st + st, 'lt': self.starting_lt + lt,
            'ca_ordinary': salary + (ca_distributions + interest) * self.fx,
            'ca_gain': self.ca_ytd + ca_gain, 'ca_bank': self.ca_bank,
        }

    def accounts(self, st, lt, ca_gain):
        from ..merrillfront_tax import evaluate_bridge, policies
        values = evaluate_bridge('annual', self.inputs(st, lt, ca_gain), **policies(self.profile))
        return {key: float(value) for key, value in values.items()}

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

    def marginal_lt_rate(self, step=1000.0):
        """The engine's US tax before credits on ``step`` more of long-term
        gain, per dollar."""
        return (self.assess(0.0, step, 0.0)[0]['us_tax'] - self.assess(0.0, 0.0, 0.0)[0]['us_tax']) / step

    def value(self, st, lt, ca_gain, r: _Rates, config):
        """The search's cost of these sales, over the graph."""
        after = self.accounts(st, lt, ca_gain)
        before = self.accounts(0.0, 0.0, 0.0)
        return self._valued(after, before, st, lt, ca_gain, r.rate_lt, config)

    def priced(self, st, lt, ca_gain, config):
        """The reported cost of these sales: the same valuation, of the
        engine's figures, with future US gains at the engine's marginal rate."""
        after, _ = self.assess(st, lt, ca_gain)
        before, _ = self.assess(0.0, 0.0, 0.0)
        return float(self._valued(after, before, st, lt, ca_gain, self.marginal_lt_rate(), config))

    def valuation_terms(self, us_rate, config):
        # Loss utilization is uncertain; use the declared holding horizon,
        # and expose the retained asset instead of calling a bank free room.
        target = config.allocations.get(config.default_allocation or 'target', {})
        discount = config.cma.portfolio_mu({c: float(w) for c, w in target.items()}) if config.cma and target else 0.07
        from ..merrillfront_tax import parameters
        ca_rate = float(self.profile.canada_federal_brackets[-1].rate + self.profile.canada_bc_brackets[-1].rate) if self.profile.canada_federal_brackets and self.profile.canada_bc_brackets else 0.0
        return dict(tail_discount=(1+discount)**-config.expected_holding_years,
            discount_factors=[(us,ca,(1+discount)**-years) for us,ca,years in self.future_loss_uses if years < config.expected_holding_years],
            us_rate=us_rate, ca_rate=ca_rate, fx=self.fx, step_up=config.step_up_at_death,
            inclusion=parameters(year=self.profile.brackets_year or 2026)['inclusion'])

    def _valued(self, after, before, st, lt, ca_gain, us_rate, config):
        from ..merrillfront_tax import evaluate_bridge
        inputs = {'us_tax_after': after['us_tax'], 'us_tax_before': before['us_tax'],
                  'ca_tax_after': after['ca_tax_cad'], 'ca_tax_before': before['ca_tax_cad'],
                  'us_bank_after': after['carryforward_st']+after['carryforward_lt'],
                  'us_bank_before': before['carryforward_st']+before['carryforward_lt'],
                  'ca_bank_after': after['ca_bank'], 'ca_bank_before': before['ca_bank'],
                  'us_gain': st+lt, 'ca_gain': ca_gain}
        result = evaluate_bridge('valuation', inputs, **self.valuation_terms(us_rate, config))
        return float(result['value'])


def load_joint_tax(portfolio, config, profile, dividends, qualified, ytd, capital_gain_distributions=0):
    from ..facts import active_export_pair, export_fx_cad_usd
    from ..shared_basis import load_shared_basis
    from ..acb_reset import _canon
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
    pools = (shared.pools, shared.high_pools, shared.low_pools)
    native_basis = {i: tuple(lot.quantity * group[_canon(lot.symbol)].per_share for group in pools)
                    for i, lot in enumerate(portfolio.lots)}
    gains = [{i: float(lot.market_value * fx - native_basis[i][scenario])
              for i, lot in enumerate(portfolio.lots)} for scenario in range(len(pools))]
    bank = bank_before_year(config.canada_net_capital_loss_cad, shared, clock.today().year, config.canada_loss_bank_as_of_year)
    from ..constants import CAN_INCLUSION_RATE
    cash = max(Decimal(0), portfolio.cash.usd_balance - config.min_cash_reserve)
    future_uses = []
    market_value = sum((lot.market_value for lot in portfolio.lots), Decimal(0))
    ca_gain_ratio = max(0.0, sum(gains[0].values()) / float(market_value)) if market_value > 0 else 0.0
    flows = [(n.target_date, 0, n.amount) for n in config.expected_cash_inflows]
    flows += [(n.target_date, 1, -n.amount) for n in config.future_cash_needs]
    for when, _, amount in sorted(flows):
        if when < clock.today():
            continue
        cash += amount
        if cash < 0:
            sale = float(-cash)
            future_uses.append((sale * float(portfolio.gain_ratio), sale * ca_gain_ratio * float(CAN_INCLUSION_RATE),
                                (when - clock.today()).days / 365.25))
            cash = Decimal(0)
    return JointTaxModel(profile, float(ytd.net_st - config.loss_carryforward_st),
                         float(ytd.net_lt - config.loss_carryforward_lt) + float(capital_gain_distributions), float(dividends), float(qualified),
                         float(shared.net_for_year(clock.today().year)), float(bank), float(fx),
                         *gains, float(shared.ytd_low), float(shared.ytd_high),
                         f'Provisional native CAD basis from {shared.source}, as of {shared.as_of}. '
                         'US and Canadian tax are before credits; loss benefits assume no household wash or superficial losses. '
                         'Loss assets reflect scheduled withdrawals and the remaining holding horizon; future use and US LT character of future withdrawals are assumptions.',
                         float(dividends) + float(capital_gain_distributions), tuple(future_uses),
                         float(config.loss_carryforward_st), float(config.loss_carryforward_lt),
                         portfolio.broker_interest_ytd, native_cad_basis=native_basis, native_cad_per_usd=fx)


def _verified_joint_plan(model, plan, portfolio, config):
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

    st = float(tax['sale_gain_st_usd'])
    lt = float(tax['sale_gain_lt_usd'])
    marginal_lt = model.marginal_lt_rate()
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
            'before_credit_economic_cost_usd': float(model._valued(
                after, before, st, lt, gain, marginal_lt, config)),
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


def assess_joint_plan(model, plan, portfolio, config):
    """Read the rounded assessment or assess an unrounded planning scenario."""
    if getattr(plan, "verification_receipt", None):
        return _verified_joint_plan(model, plan, portfolio, config)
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
                           'ca_bank_after_cad': a['ca_bank'],
                           'before_credit_economic_cost_usd': scenario.priced(st, lt, gain, config)}
    return {'us_incremental_tax_usd': after['us_tax'] - before['us_tax'],
            'us_carryforward_st': after['carryforward_st'], 'us_carryforward_lt': after['carryforward_lt'],
            'us_carryforward_st_before': before['carryforward_st'], 'us_carryforward_lt_before': before['carryforward_lt'],
            'ca': scenarios, 'provenance': model.provenance,
            'engine_receipt': {'before': before_receipt, 'after': after_receipt},
            # Both countries once each has credited the other (treaty Art. XXIV), USD.
            'combined_household_tax': after['household_tax'] - before['household_tax']}
