"""Check the factorization and the native search certificate against exact costs."""
from dataclasses import replace
from decimal import Decimal as D

import numpy as np
import pytest

from src.planner.config import AssetCMA, CapitalMarketAssumptions
from src.planner.optimizer import ProblemData, build_and_solve, filter_rebal_lots
from src.planner.optimizer.native import _factors
from src.planner.optimizer.objective import _drift_sigma, _drift_penalty_coeff
from src.planner.optimizer.types import _Rates, search_passed
from tests.planner.test_optimizer import _config, _etf_lot, _stk_lot


def _two_asset_book() -> tuple[ProblemData, _Rates]:
    cma = CapitalMarketAssumptions(
        assets={
            "US": AssetCMA(mu=0.05, sigma=0.158),
            "Bonds": AssetCMA(mu=0.04, sigma=0.055),
        },
        correlations={"US_Bonds": -0.1},
    )
    config = _config(cma=cma)
    data = ProblemData.build(
        etf_loss_lots=[], stk_loss_lots=[], symbol_infos={},
        allocation={"US": D("600000"), "Bonds": D("400000")},
        target_pct={"US": D("0.60"), "Bonds": D("0.40")},
        config=config, cash_available=D("0"), simplification_value=0.0,
        buy_symbols_list=[],
        etf_rebal_lots=[_etf_lot("VTI", 1000, 100, "US")],
    )
    r = _Rates(rate_st=0.32, rate_lt=0.24, cv_st=0.3, cv_lt=0.2,
               free_room=0.0, blended_gain_rate=0.3, V=1_000_000.0)
    return data, r


def test_factor_reproduces_covariance():
    data, rates = _two_asset_book()
    factors = np.asarray(_factors(data, rates))
    np.testing.assert_allclose(factors.T @ factors, _drift_sigma(data) * _drift_penalty_coeff(rates, data),
                               atol=1e-16)


def _small_problem() -> tuple[ProblemData, D, D, D]:
    """Two binaries (one ETF sell, one stock harvest) + one rebal lot,
    so the drift path is active and enumeration is 4 QPs."""
    tv = D("1000000")
    alloc = {"US": D("750000"), "Bonds": D("250000")}
    tgt = {"US": D("0.60"), "Bonds": D("0.40")}
    rebal_candidate = _etf_lot("VTI", 200_000, 30_000, "US",
                               is_long_term=True, idx=1)
    data = ProblemData.build(
        etf_loss_lots=[_etf_lot("VEA", 50_000, -4_000, "US", idx=0)],
        stk_loss_lots=[_stk_lot("AAPL", 30_000, -2_500, idx=2)],
        symbol_infos={},
        allocation=alloc,
        target_pct=tgt,
        config=_config(),
        cash_available=D("5000"),
        simplification_value=200.0,
        buy_symbols_list=[("BND", "Bonds"), ("VTI", "US")],
        drift_band=0.05,
        etf_rebal_lots=filter_rebal_lots([rebal_candidate], alloc, tgt, tv),
    )
    return data, tv, D("-25000"), D("80000")


def test_economic_search_requires_independent_checked_incumbents():
    data, *args = _small_problem()
    plan = build_and_solve(data, *args)
    assert search_passed(plan.solver_status, plan.diagnostics)
    proof = plan.diagnostics
    assert proof["checks"] == ["verified"]
    assert 0 <= proof["gap_usd"] <= 1
    assert not search_passed("feasible", dict(proof, checks=["unverified"]))
    assert not search_passed("feasible", dict(proof, gap_usd=1.01))


def test_enumerated_whole_lot_optimum_is_inside_the_certificate():
    # One trim can sell 0 through 10 shares. No purchases, gains or fees.
    # The exact identity-weighted objective is 0.1 * squared drift / wealth.
    lot = replace(_etf_lot("ABC", 10000, 0, "US", idx=0), quantity=D(10))
    config = replace(_config(), cma=None, min_commission=D(0), commission_per_share=D(0),
                     estimated_spread_pct=D(0))
    data = ProblemData.build(
        etf_loss_lots=[], stk_loss_lots=[], symbol_infos={},
        allocation={"US": D("66400")}, target_pct={"US": D("0.60")},
        config=config, cash_available=D(0), simplification_value=0., buy_symbols_list=[],
        etf_rebal_lots=[lot], drift_band=.1)
    result = build_and_solve(replace(data, source_quantities={0: ("ABC", D(10))}),
                             D(100000), D(0), D(0))
    proof = result.diagnostics
    best = min(.1 * (6400 - 1000 * q)**2 / 100000 for q in range(11))
    assert proof["lower_bound"] <= best + 1e-6
    assert proof["lower_bound"] + proof["gap_usd"] >= best - 1e-6
    assert proof["economic_cost_usd"] == pytest.approx(best, abs=1.01)
    assert result.net_tax_change == 0  # Allocation risk is not a tax.
    assert proof["gap_usd"] <= 1.


def test_integer_fit_respects_the_reinvestment_floor_when_nearest_rounds_down():
    from src.planner.optimizer.native import invoke
    request = dict(
        buys=[dict(symbol="FUND", mark=10, desired=21, exposure={"US": 1})],
        post_trade={"US": 21}, sales={}, anchor={"US": 21}, limits={"US": [21, 40]},
        opening_cash=35, reserve=0, floor=0, company=None, seconds=5,
        fees=dict(minimum=0, commission=0, spread=0, limit_buffer=0))
    fit = invoke('fit', request)
    assert fit['orders'] == [dict(symbol='FUND', shares=3, limit='10.00', dollars='30.00')]
    assert fit['checks'] == ['verified']
    with pytest.raises(ValueError, match='infeasible'):
        invoke('fit', dict(request, opening_cash=29))


def test_equity_range_and_sale_block_preserve_the_economic_objective():
    lots = [replace(_etf_lot("ABC", 100, 10, "US", idx=i), quantity=D(10)) for i in [0, 1]]
    data = ProblemData.build(
        etf_loss_lots=[], stk_loss_lots=[], symbol_infos={},
        allocation={"US": D("200"), "Bonds": D(0)}, target_pct={"US": D(".75"), "Bonds": D(".25")},
        config=_config(), cash_available=D(0), simplification_value=0., buy_symbols_list=[("DEF", "Bonds")],
        etf_rebal_lots=lots, drift_band=.5)
    data = replace(data, equity_range=(D(130), D(150)), blocked_sales=frozenset({0}),
                   source_quantities={0: ("ABC", D(10)), 1: ("ABC", D(10))})
    result = build_and_solve(data, D(200), D(0), D(0))
    assert [(s.lot_idx, s.quantity) for s in result.etf_rebal_sells] == [(1, D(5))]
    diagnostic = result.diagnostics
    assert diagnostic["checks"] == ["verified"]
    assert sum(diagnostic["components_usd"].values()) == pytest.approx(diagnostic["economic_cost_usd"])
    assert diagnostic["gap_usd"] <= 1
    assert "turnover" not in diagnostic["components_usd"]


def test_fitter_charges_only_active_orders_and_enforces_total_equity():
    from src.planner.optimizer.native import invoke
    request = dict(
        buys=[dict(symbol=s, mark=10, desired=v, exposure={s: 1})
              for s, v in [('US', 9), ('Intl', 1)]],
        post_trade={'US': 9, 'Intl': 1}, sales={}, anchor={'US': 9, 'Intl': 1},
        opening_cash=11, reserve=0, floor=0, company=None, seconds=5,
        fees=dict(minimum=1, commission=0, spread=0, limit_buffer=0))
    result = invoke('fit', dict(request, equity_range=[10, 10]))
    assert [(row['symbol'], row['shares']) for row in result['orders']] == [('US', 1)]
    with pytest.raises(ValueError, match='infeasible'):
        invoke('fit', dict(request, equity_range=[11., 20.]))
