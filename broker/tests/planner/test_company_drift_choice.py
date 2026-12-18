"""Hand-checkable company-drift choices, invented inputs only.

VT holds four invented companies at 25% each. Each STK_* "fund" is one company,
which is how a directly held stock looks to the optimizer. The account holds
STK_A (slightly overweight, embedded gain) and STK_B (underweight) plus cash.
Equity target is 90% of $2,000 = $1,800, i.e. $450 per company.

Before: A $500 (+50), B $300 (-150), C $0 (-450), D $0 (-450). $1,050 of
cash is deployable after the reserve and costs:
exactly enough to bring B, C and D to target. A stays +$50 (selling it realizes
a gain). The right plan buys only B, C and D and overshoots none of them.
"""
from dataclasses import replace
from datetime import date
from decimal import Decimal as D
import json
import os
from pathlib import Path

import pytest

from src.planner.config import Config, Equivalents, RebalanceRule, SymbolMapping, TaxRates
from src.planner.merrillfront_trades import module
from src.planner.optimizer import OptimizerInputs, compute_optimal_actions
from src.planner.optimizer import composition
from src.planner.optimizer.composition import CompositionPolicy
from src.planner.types import Cash, Portfolio, TaxLot

DAY = date(2026, 10, 5)
STOCKS = ('STK_A', 'STK_B', 'STK_C', 'STK_D')
TARGET = 450.0


@pytest.fixture
def inputs(tmp_path, monkeypatch):
    from src.planner import clock
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    monkeypatch.setattr(clock, 'today', lambda: DAY)
    module('composition')
    from tools.facts.compositions import Store
    binary = Path(os.environ['MERRILLFRONT_BIN_DIR']) / 'finplan'
    source = dict(provider='vanguard', page='https://example.invalid/page',
                  url='https://example.invalid/file', min_published_weight=1, max_turnover=.9)
    funds = ('VT',) + STOCKS
    bond = 'INVENTED_BOND'
    store = Store(tmp_path / 'store', dict(schema_version=1, sources={s: source for s in funds},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    rows = [dict(holdingName=f'Invented {n}', ticker=n, cusip=f'{c}101', country='US')
            for n, c in (('ASH', '111111'), ('BIRCH', '222222'), ('CEDAR', '333333'), ('DOGWOOD', '444444'))]
    weights = {'VT': (25, 25, 25, 25)}
    for i, symbol in enumerate(STOCKS):
        weights[symbol] = tuple(100 if j == i else 0 for j in range(4))
    for symbol, ws in weights.items():
        raw = json.dumps({'latestEffectiveDate': DAY.isoformat(), DAY.isoformat(): {'equity': [
            dict(r, percentOfFunds=w) for r, w in zip(rows, ws) if w]}}).encode()
        store.ingest(symbol, raw, DAY)
    bundle = store.freeze(list(funds), DAY)
    lots = (TaxLot('STK_A', D(50), D(250), date(2023, 1, 1), D(10), date(2023, 1, 1)),
            TaxLot('STK_B', D(30), D(300), date(2023, 1, 1), D(10), date(2023, 1, 1)))
    portfolio = Portfolio(lots, Cash('USD', D(1200)), (), (), DAY)
    mapping = SymbolMapping(_mappings={**{s: {'US': D(1)} for s in funds}, bond: {'Bonds': D(1)}}, _default={'US': D(1)}, _strict=True)
    config = Config(allocations={'target': {'US': D('.9')}}, default_allocation='target',
        eligible_funds=list(STOCKS), tolerance=D('.01'), expense_ratios={},
        tax_rates=TaxRates(short_term=D('.32'), long_term=D('.24')), max_data_staleness_days=2,
        wash_sale_window_days=31, buy_limit_buffer=D('0'), commission_per_share=D('.0035'),
        min_commission=D('.35'), estimated_spread_pct=D('0'), min_cash_reserve=D(100),
        loss_carryforward_st=D(0), loss_carryforward_lt=D(0), future_cash_needs=(), expected_cash_inflows=(),
        # A wide stock band keeps the band out of these cases; a sale needs only a gain below $10 per dollar of excess.
        rule=RebalanceRule(D('.1'), D('.2'), D('.95'), D('.99'), D(10), D('.1'), D('.002'), D(5), bond))
    policy = CompositionPolicy(bundle=bundle, direct_rows=[],
        allocation=dict(equity='.9', bond='0', reit='0', cash='.1'),
        security_classes={**{s: 'Equity' for s in funds}, bond: 'Bond'},
        binary=binary, today=DAY, max_company_drift_weight='.25', target_basis='published_stock_only_v1', identity_basis='identifiers_only_v1')
    return OptimizerInputs(portfolio, mapping, Equivalents(_pairs={}), config, {'US': D('.9')},
        drift_band=.2, composition_policy=policy, simplification_value=0)


def drifts(plan):
    after = plan.composition_review['result']['after']['companies']
    return {name: float(row['drift_usd']) for name, row in after.items()}


def bought(plan):
    return {b.symbol: float(b.dollars) for b in plan.buys}


def test_cash_goes_to_underweight_companies_without_overshoot(inputs):
    plan = compute_optimal_actions(inputs)
    assert plan.solver_status == 'optimal'
    buys = bought(plan)
    assert buys.get('STK_A', 0) == pytest.approx(0, abs=1)
    assert buys == pytest.approx({'STK_B': 150, 'STK_C': 450, 'STK_D': 450}, abs=5)
    for name, drift in drifts(plan).items():
        if not name.endswith('111111'):  # every company but A ends on target
            assert abs(drift) <= 5, (name, drift)  # tangent-cut slack


def test_without_penalty_the_choice_is_arbitrary_inside_the_band(inputs, monkeypatch):
    """Why the penalty exists: with it off the solver parks cash on overweight A."""
    monkeypatch.setattr(composition, 'COMPANY_IDIOSYNCRATIC_VOL', 0.0)
    plan = compute_optimal_actions(inputs)
    assert plan.composition_review['result']['within_band']
    assert sum(abs(x) for x in drifts(plan).values()) > 500


def test_whole_share_orders_follow_the_rules_basket(inputs):
    from src.planner.composition_workflow import propose
    prices = {s: D(10) for s in ('VT', 'INVENTED_BOND', *STOCKS)}
    result = propose(inputs, prices=prices, quote_dates={s: DAY for s in prices}, allow_identifier_matching=True)
    # Both held companies stand above their targets (a quarter of the $800 held); the rule buys the benchmark fund and nothing else.
    assert {s.symbol for s in result.plan.sells} == {'STK_A', 'STK_B'}
    intended = {buy.symbol: buy.dollars for buy in result.intended_buys}
    emitted = {order.symbol: float(order.price * order.shares) for order in result.orders}
    assert intended.keys() == emitted.keys() == {'VT'}
    assert all(abs(emitted[s] - intended[s]) <= 10 for s in intended)
    assert all(order.shares == int(order.shares) for order in result.orders)
    assert result.plan.composition_review['result']['within_band']


def direct_lots(inputs):
    """STK_A's company held directly in two lots, the second close to its cost."""
    a, b = inputs.portfolio.lots
    old = replace(a, symbol='ASH_DIRECT', quantity=D(30), cost_basis=D(100))
    high_basis = replace(old, cost_basis=D(299))
    # The rule leaves cash alone, so the mandate asks for the stock the household already holds.
    policy = replace(inputs.composition_policy, max_company_drift_weight='.065',
                     allocation=dict(equity='.4', bond='0', reit='0', cash='.6'),
                     direct_rows=[dict(ticker='ASH_DIRECT', name='Invented ASH', cusip='111111101')],
                     security_classes=dict(inputs.composition_policy.security_classes, ASH_DIRECT='Equity'))
    mapping = replace(inputs.mapping, _mappings=dict(inputs.mapping._mappings, ASH_DIRECT={'US': D(1)}))
    data = replace(inputs, portfolio=replace(inputs.portfolio, lots=(old, high_basis, b),
                                            cash=Cash('USD', D(1100))), mapping=mapping,
                   config=replace(inputs.config, eligible_funds=['VT', *STOCKS[1:]]),
                   composition_policy=policy)
    return old, data, policy


def test_rule_sells_a_direct_stocks_lot_nearest_its_cost(inputs):
    from src.planner.composition_workflow import propose
    old, data, policy = direct_lots(inputs)
    prices = {s: D(10) for s in ('VT', 'INVENTED_BOND', *STOCKS)}
    result = propose(data, prices=prices, quote_dates={s: DAY for s in prices}, allow_identifier_matching=True)
    sold = {s.lot_idx: s.quantity for s in result.plan.sells if s.symbol == old.symbol}
    # The lot at its cost (index 1) goes whole before the embedded-gain lot (index 0) is touched, and that one only in part.
    assert sold[1] == 30 and 0 < sold[0] < 30
    assert {o.symbol for o in result.orders} == {'VT'}


def test_comparison_can_trim_high_basis_direct_lot_and_buy_only_benchmark(inputs):
    """The lot optimizer's variants, solved directly."""
    old, data, policy = direct_lots(inputs)
    data = replace(data, experiment_stock_trims=True)
    benchmark = compute_optimal_actions(replace(data, benchmark_equity_buys_only=True,
                                               composition_policy=replace(policy, max_company_drift_weight='.3')))
    assert {b.symbol for b in benchmark.buys} == {'VT'}

    # Even below the $800 issuer band both direct lots can supply partial sales.
    ordinary = compute_optimal_actions(replace(data, experiment_stock_trims=False,
                                              composition_policy=replace(policy, max_company_drift_weight='.4')))
    assert ordinary.diagnostics['trim_lots'] == 3  # two direct lots and one fund
    assert benchmark.diagnostics['trim_lots'] == 2


def test_sparse_risk_cuts_price_the_full_tangent_grid(inputs):
    plan = compute_optimal_actions(inputs)
    model = plan.composition_review['packet']['model']
    wealth = float(model['before']['portfolio_usd'])
    coeff = composition.company_risk_coeff(model, inputs.config)
    points = [0., *(wealth * 1e-4 * 2**k for k in range(13))]
    # A direct full-grid evaluation on the emitted cent-rounded purchases.
    cost = sum(max(2 * p * abs(float(drift)) - p*p for p in points) * coeff
               for drift in drifts(plan).values())
    assert plan.diagnostics['company_risk_usd'] == pytest.approx(cost, abs=.01)
