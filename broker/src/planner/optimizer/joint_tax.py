"""Separate US and Canadian ledgers on one set of sale decisions.

The objective is a before-credit planning scenario, not a combined tax bill.
US character netting and annual brackets are piecewise linear, including
NIIT and the ordinary loss deduction. Canada uses native CAD pools, credits,
and an allowable-basis bank. Both countries retain unused loss assets.
Numeric evaluation and the MILP use the same accounting, with independent
tests against direct Rust Decimal evaluation. No blended jurisdiction rate or invented FTC.
"""
from dataclasses import dataclass
from decimal import Decimal

import cvxpy as cp

from ..tax import PortfolioTaxProfile
from .types import ProblemData, _Rates, _Vars


class Hinges:
    """Exact positive parts; binaries enforce both sides even for credits."""
    def __init__(self, bound: float = 1e8):
        self.constraints: list = []
        self.bound = bound / 1000

    def positive(self, x):
        if not isinstance(x, cp.Expression):
            return max(0.0, float(x))
        if x.is_constant():
            return max(0.0, float(x.value))
        y = cp.Variable(nonneg=True)
        side = cp.Variable(boolean=True)
        z = x / 1000
        self.constraints.extend([y >= z, y <= z + self.bound * (1 - side),
                                 y <= self.bound * side])
        return 1000 * y

    def minimum(self, a, b):
        return a - self.positive(a - b)

    def bracket_tax(self, income, brackets):
        from ..merrillfront_tax import compile_tax, evaluate
        graph = compile_tax('brackets', brackets=[(b.floor, b.rate) for b in brackets])
        return evaluate(graph, {'income': income}, positive=self.positive, number=float)['tax']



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

    def inputs(self, st, lt, ca_gain):
        p = self.profile
        salary = float(p.canada_salary_cad if p.canada_salary_cad is not None else p.canada_salary * Decimal(str(self.fx)))
        return {
            'salary': float(p.expected_salary), 'distributions': self.dividends, 'qualified': self.qualified,
            'st': self.starting_st + st, 'lt': self.starting_lt + lt,
            'ca_ordinary': salary + (self.dividends if self.ca_distributions_usd is None else self.ca_distributions_usd) * self.fx,
            'ca_gain': self.ca_ytd + ca_gain, 'ca_bank': self.ca_bank,
        }

    def accounts(self, st, lt, ca_gain, h: Hinges):
        from ..merrillfront_tax import annual_program, evaluate
        return evaluate(annual_program(self.profile), self.inputs(st, lt, ca_gain),
                        positive=h.positive, number=float)

    def assess(self, st, lt, ca_gain):
        from ..merrillfront_tax import assess_tax, policies
        values, audit = assess_tax('annual', self.inputs(st, lt, ca_gain), **policies(self.profile))
        return {key: float(value) for key, value in values.items()}, audit

    def value(self, st, lt, ca_gain, r: _Rates, config, h: Hinges):
        after = self.accounts(st, lt, ca_gain, h)
        before = self.accounts(0.0, 0.0, 0.0, Hinges())
        # Loss utilization is uncertain; use the declared holding horizon,
        # and expose the retained asset instead of calling a bank free room.
        target = config.allocations.get(config.default_allocation or 'target', {})
        discount = config.cma.portfolio_mu({c: float(w) for c, w in target.items()}) if config.cma and target else 0.07
        from ..merrillfront_tax import compile_tax, evaluate, parameters
        ca_rate = float(self.profile.canada_federal_brackets[-1].rate + self.profile.canada_bc_brackets[-1].rate) if self.profile.canada_federal_brackets and self.profile.canada_bc_brackets else 0.0
        graph = compile_tax('valuation', tail_discount=(1+discount)**-config.expected_holding_years,
            discount_factors=[(us,ca,(1+discount)**-years) for us,ca,years in self.future_loss_uses if years < config.expected_holding_years],
            us_rate=r.rate_lt, ca_rate=ca_rate, fx=self.fx, step_up=config.step_up_at_death,
            inclusion=parameters(year=self.profile.brackets_year or 2026)['inclusion'])
        inputs = {'us_tax_after': after['us_tax'], 'us_tax_before': before['us_tax'],
                  'ca_tax_after': after['ca_tax_cad'], 'ca_tax_before': before['ca_tax_cad'],
                  'us_bank_after': after['carryforward_st']+after['carryforward_lt'],
                  'us_bank_before': before['carryforward_st']+before['carryforward_lt'],
                  'ca_bank_after': after['ca_bank'], 'ca_bank_before': before['ca_bank'],
                  'us_gain': st+lt, 'ca_gain': ca_gain}
        return evaluate(graph, inputs, positive=h.positive, number=float)['value']


def lot_decisions(v: _Vars, d: ProblemData):
    for lots, variable in ((d.etf_loss_lots, v.sell), (d.stk_loss_lots, v.harvest), (d.etf_rebal_lots, v.rebal)):
        for index, lot in enumerate(lots):
            yield lot, variable[index]
    for symbol in d.symbols_list:
        for lot in d.symbol_infos[symbol].gaining_lots:
            yield lot, v.consol[d.sym_idx[symbol]]


def joint_objective(v: _Vars, r: _Rates, d: ProblemData):
    model = d.joint_tax
    h = Hinges(bound=10 * (r.V * max(1.0, model.fx) + abs(model.starting_st) + abs(model.starting_lt) + model.ca_bank + float(model.profile.expected_salary) + 1e6))
    st = lt = ca = 0.0
    for lot, decision in lot_decisions(v, d):
        if lot.is_long_term:
            lt += float(lot.pnl) * decision
        else:
            st += float(lot.pnl) * decision
        ca += model.ca_gain_per_lot[lot.idx] * decision
    value = model.value(st, lt, ca, r, d.config, h)
    return value, h.constraints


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
    dividends = Decimal(str(dividends)) + portfolio.broker_interest_ytd
    if profile.brackets_year != clock.today().year:
        from ..facts import FactsUnavailable
        raise FactsUnavailable('Update statutory tax tables in merrillfront for the planning year')
    positions, _ = active_export_pair(facts)
    shared = load_shared_basis(facts, positions, portfolio.lots)
    fx = Decimal(1) / export_fx_cad_usd(positions)
    gains = []
    for pools in (shared.pools, shared.high_pools, shared.low_pools):
        gains.append({i: float(lot.market_value * fx - lot.quantity * pools[_canon(lot.symbol)].per_share)
                      for i, lot in enumerate(portfolio.lots)})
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
                         float(dividends) + float(capital_gain_distributions), tuple(future_uses))


def assess_joint_plan(model, plan, portfolio, config):
    """Reprice the emitted quantities, preserving both country ranges."""
    from dataclasses import replace
    from .solver import _compute_rates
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
    rates = _compute_rates(config, None, 0.0, {}, Decimal(str(model.starting_st + model.starting_lt)), Decimal(0), portfolio.total_value)
    from ..tax_engine import TaxEngine, TaxProfile
    # Marginal future-asset rates use the same statutory profile as today.
    p = model.profile
    engine = TaxEngine(TaxProfile(p.filing_status, float(p.standard_deduction),
                 [(float(b.floor), float(b.rate)) for b in p.ordinary_brackets],
                 [(float(b.floor), float(b.rate)) for b in p.lt_cap_gains_brackets],
                 niit_threshold=float(p.niit_threshold), niit_rate=float(p.niit_rate)))
    marginal = engine.optimizer_rates(float(p.expected_salary), model.dividends + max(0, model.starting_st + model.starting_lt))
    rates = replace(rates, rate_st=marginal.short_term, rate_lt=marginal.long_term)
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
                           'before_credit_economic_cost_usd': float(scenario.value(st, lt, gain, rates, config, Hinges()))}
    return {'us_incremental_tax_usd': after['us_tax'] - before['us_tax'],
            'us_carryforward_st': after['carryforward_st'], 'us_carryforward_lt': after['carryforward_lt'],
            'us_carryforward_st_before': before['carryforward_st'], 'us_carryforward_lt_before': before['carryforward_lt'],
            'ca': scenarios, 'provenance': model.provenance,
            'engine_receipt': {'before': before_receipt, 'after': after_receipt},
            'combined_household_tax': None}
