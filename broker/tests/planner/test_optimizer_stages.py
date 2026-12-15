"""Per-stage tests for the optimizer pipeline.

Covers the stages in src/planner/optimizer/stages.py. End-to-end behavior
is already exercised by test_characterization.py and test_optimizer*.py;
these tests pin down each stage's contract in isolation.
"""

from datetime import date, timedelta
from decimal import Decimal as D

import pytest

from src.planner.config import (
    Config,
    Equivalents,
    FutureCashNeed,
    SymbolMapping,
    TaxRates,
)
from src.planner.consolidation import YtdTaxPosition
from src.planner.optimizer.errors import (
    MissingSwapTargetError,
    PostconditionViolation,
)
from src.planner.optimizer.stages import (
    AllocationState,
    BuyRouting,
    Classification,
    TaxPosition,
    assemble_plan,
    classify,
    compute_allocation_state,
    compute_tax_position,
    enforce_postconditions,
    require_swap_targets,
    route_buys,
)
from src.planner.optimizer.trade_plan import BuyAction, SellAction, TradePlan
from src.planner.optimizer.types import LotAction, OptimizerResult
from src.planner.types import Cash, Portfolio, TaxLot


# ---------------------------------------------------------------------------
# Fixtures (kept minimal — full scenarios live in test_characterization.py)
# ---------------------------------------------------------------------------

TODAY = date(2026, 4, 4)
LT_OPEN = TODAY - timedelta(days=800)


def _mapping() -> SymbolMapping:
    return SymbolMapping(
        _mappings={
            "VTI":  {"US": D("1")},
            "ITOT": {"US": D("1")},
            "BND":  {"Bonds": D("1")},
            "BSV":  {"Bonds": D("1")},
        },
        _default={"US": D("1")},
        _strict=False,
    )


def _equivalents(*, with_bnd_target: bool = True) -> Equivalents:
    pairs = {"VTI": "ITOT", "ITOT": "VTI"}
    if with_bnd_target:
        pairs["BND"] = "BSV"
        pairs["BSV"] = "BND"
    else:
        # BND present in universe but no swap target — exercises the error path.
        pairs["BND"] = None  # type: ignore[assignment]
    return Equivalents(_pairs=pairs)


def _config(**overrides) -> Config:
    defaults = dict(
        allocations={"target": {"US": D("0.85"), "Bonds": D("0.15")}},
        default_allocation="target",
        eligible_funds=["VTI", "ITOT", "BND", "BSV"],
        tolerance=D("0.01"),
        expense_ratios={},
        tax_rates=TaxRates(short_term=D("0.32"), long_term=D("0.24")),
        max_data_staleness_days=2,
        wash_sale_window_days=31,
        buy_limit_buffer=D("0.03"),
        commission_per_share=D("0.0035"),
        min_commission=D("0.35"),
        estimated_spread_pct=D("0.0001"),
        min_cash_reserve=D("0"),
        loss_carryforward_st=D("0"),
        loss_carryforward_lt=D("0"),
        future_cash_needs=(),
        expected_cash_inflows=(),
    )
    defaults.update(overrides)
    return Config(**defaults)


def _lot(symbol, qty, cost, price, open_date=LT_OPEN) -> TaxLot:
    return TaxLot(
        symbol=symbol,
        quantity=D(str(qty)),
        cost_basis=D(str(cost)),
        open_date=open_date,
        market_price=D(str(price)),
        holding_period_date=open_date,
    )


def _portfolio(lots, cash=5_000) -> Portfolio:
    return Portfolio(
        lots=tuple(lots),
        cash=Cash(currency="USD", amount=D(str(cash))),
        realized_trades=(),
        dividends=(),
        export_date=TODAY,
    )


# ---------------------------------------------------------------------------
# classify
# ---------------------------------------------------------------------------


class TestClassify:
    def test_splits_etf_lots_by_pnl(self):
        # cost_basis is TOTAL dollars, market_price is per-share.
        # VTI: mv=20_000, cost=30_000 → loss. BND: mv=4_250, cost=4_000 → gain.
        portfolio = _portfolio([
            _lot("VTI", 100, cost=30_000, price=200),  # loss
            _lot("BND", 50,  cost=4_000,  price=85),   # gain
        ])
        result = classify(portfolio, _mapping(), _equivalents())

        assert isinstance(result, Classification)
        assert {lot.symbol for lot in result.etf_loss_lots} == {"VTI"}
        assert {lot.symbol for lot in result.etf_all_lots} == {"VTI", "BND"}
        # No individual stocks in this portfolio.
        assert result.symbol_infos == {}


# ---------------------------------------------------------------------------
# require_swap_targets
# ---------------------------------------------------------------------------


class TestRequireSwapTargets:
    def test_passes_when_targets_exist(self):
        # VTI loss, has swap target ITOT — should not raise.
        portfolio = _portfolio([_lot("VTI", 100, cost=30_000, price=200)])
        classification = classify(portfolio, _mapping(), _equivalents())
        require_swap_targets(classification, _equivalents())

    def test_raises_when_target_missing(self):
        # BND loss, equivalents lists BND as a key but with no target.
        portfolio = _portfolio([_lot("BND", 50, cost=5_000, price=80)])
        equivalents = _equivalents(with_bnd_target=False)
        classification = classify(portfolio, _mapping(), equivalents)
        with pytest.raises(MissingSwapTargetError) as exc_info:
            require_swap_targets(classification, equivalents)
        assert exc_info.value.symbol == "BND"


# ---------------------------------------------------------------------------
# compute_tax_position
# ---------------------------------------------------------------------------


class TestComputeTaxPosition:
    def test_starting_overall_subtracts_carryforwards(self):
        portfolio = _portfolio([_lot("VTI", 100, cost=200, price=210)])
        config = _config(
            loss_carryforward_st=D("1000"),
            loss_carryforward_lt=D("500"),
        )
        ytd = YtdTaxPosition(
            st_gains=D("2000"), st_losses=D("0"),
            lt_gains=D("0"),    lt_losses=D("0"),
        )
        tp = compute_tax_position(portfolio, config, ytd=ytd)
        # net_st = 2000, net_lt = 0 → starting_overall = 2000 - 1000 - 500 = 500
        assert tp.starting_overall == D("500")
        # No future cash needs → no expected future gains
        assert tp.expected_future_gains == 0

    def test_uses_portfolio_realized_trades_when_ytd_none(self):
        portfolio = _portfolio([_lot("VTI", 100, cost=200, price=210)])
        config = _config()
        tp = compute_tax_position(portfolio, config, ytd=None)
        # No realized trades on the portfolio → starting_overall = 0
        assert tp.starting_overall == D("0")

    def test_expected_future_gains_scales_with_gain_ratio(self):
        # Portfolio with cost=$1000, value=$2000 → gain_ratio = 0.5
        portfolio = _portfolio([_lot("VTI", 100, cost=1_000, price=20)], cash=0)
        config = _config(
            future_cash_needs=(
                FutureCashNeed(
                    name="reno", amount=D("100000"),
                    target_date=TODAY + timedelta(days=200),
                ),
            ),
        )
        # This scenario's future need is relative to its invented TODAY.
        from src.planner import clock
        with clock.freeze(TODAY):
            tp = compute_tax_position(portfolio, config, ytd=None)
        # 100_000 * 0.5 = 50_000
        assert tp.expected_future_gains == D("50000")


# ---------------------------------------------------------------------------
# compute_allocation_state
# ---------------------------------------------------------------------------


class TestComputeAllocationState:
    def test_current_allocation_matches_lot_market_values(self):
        # cost_basis is irrelevant for allocation (uses market_value).
        portfolio = _portfolio([
            _lot("VTI", 100, cost=15_000, price=200),  # mv=20_000 US
            _lot("BND", 50,  cost=4_000,  price=85),   # mv=4_250 Bonds
        ])
        config = _config()
        target = {"US": D("0.85"), "Bonds": D("0.15")}
        classification = classify(portfolio, _mapping(), _equivalents())
        state = compute_allocation_state(
            portfolio, _mapping(), classification, target, config,
        )
        assert isinstance(state, AllocationState)
        assert state.current["US"] == D("20000")
        assert state.current["Bonds"] == D("4250")
        # No future_cash_needs → no bond floor.
        assert state.cashflow_bond_floor == 0.0

    def test_bond_target_is_floor_sets_floor_to_target_dollars(self):
        """The bond sleeve is a standing liquidity reserve: with the flag
        set, the target binds from below even with no dated cash needs.

        Regression: with only deviation pricing, near-zero Treasury vol
        let the optimizer plan the whole sleeve into equities.
        """
        portfolio = _portfolio([
            _lot("VTI", 100, cost=15_000, price=200),  # mv=20_000 US
            _lot("BND", 50,  cost=4_000,  price=85),   # mv=4_250 Bonds
        ])
        config = _config(bond_target_is_floor=True)
        target = {"US": D("0.85"), "Bonds": D("0.15")}
        classification = classify(portfolio, _mapping(), _equivalents())
        state = compute_allocation_state(
            portfolio, _mapping(), classification, target, config,
        )
        # 15% of (24,250 lots + 5,000 cash) = 4,387.50
        assert state.cashflow_bond_floor == pytest.approx(
            0.15 * float(portfolio.total_value))


# ---------------------------------------------------------------------------
# route_buys
# ---------------------------------------------------------------------------


class TestRouteBuys:
    def test_returns_directions_for_eligible_funds(self):
        portfolio = _portfolio([
            _lot("VTI", 100, cost=30_000, price=200),  # loss → ITOT joins
        ])
        classification = classify(portfolio, _mapping(), _equivalents())
        routing = route_buys(classification, _config())

        assert isinstance(routing, BuyRouting)
        # VTI's loss brings ITOT (swap target) into the buy universe; VTI
        # stays buyable — C15 ties that to the harvest decision.
        assert routing.directions["VTI"].can_buy is True
        assert routing.directions["ITOT"].can_buy is True
        symbols = {sym for sym, _cls in routing.buy_symbols_list}
        assert {"VTI", "ITOT"} <= symbols

    def test_swap_allowlist_keeps_unlisted_replacements_out(self):
        portfolio = _portfolio([_lot("VTI", 100, cost=30_000, price=200)])
        classification = classify(portfolio, _mapping(), _equivalents())
        settings = dict(eligible_funds=["VTI", "BSV"])
        assert "ITOT" in route_buys(classification, _config(**settings)).directions
        routing = route_buys(classification, _config(**settings, allowed_swap_funds=()),
                             blocked=frozenset({"VTI"}))
        assert set(routing.directions) == {"VTI", "BSV"}
        assert routing.buy_symbols_list == (("BSV", "Bonds"),)
        assert classification.etf_loss_lots
        allowed = route_buys(classification, _config(**settings, allowed_swap_funds=("ITOT",)))
        assert allowed.directions["ITOT"].can_buy

    def test_recent_loss_sale_blocks_buys(self):
        portfolio = _portfolio([
            _lot("VTI", 100, cost=30_000, price=200),
        ])
        classification = classify(portfolio, _mapping(), _equivalents())
        routing = route_buys(classification, _config(),
                             blocked=frozenset({"ITOT"}))

        assert routing.directions["ITOT"].can_buy is False
        symbols = {sym for sym, _cls in routing.buy_symbols_list}
        assert "ITOT" not in symbols


# ---------------------------------------------------------------------------
# assemble_plan
# ---------------------------------------------------------------------------


def _consol_result(
    stock_harvests=(),
    consolidations=(),
    total_losses=D("0"),
    total_gains=D("0"),
) -> OptimizerResult:
    return OptimizerResult(
        etf_sells=(),
        stock_harvests=tuple(stock_harvests),
        consolidations=tuple(consolidations),
        deferred_for_lt=(),
        buys={"US": D("0")},
        buy_symbols={},
        total_losses_harvested=total_losses,
        total_gains_realized=total_gains,
        net_tax_change=D("0"),
        transaction_cost=D("5"),
        simplification_value=D("100"),
        net_benefit=D("0"),
        tax_alpha=D("0"),
        solver_status="optimal",
    )


class TestAssemblePlan:
    def test_tags_consolidated_sells(self):
        # Build a minimal classification and OptimizerResult, exercise the
        # consolidate-tagging branch. Updated for executable consolidation:
        # consolidated symbols must be individual stocks with a SymbolInfo
        # entry (assemble_plan now reads their gain lots from it), so use a
        # stock ("ACME", unmapped → default US class) rather than an ETF.
        portfolio = _portfolio([_lot("ACME", 10, cost=2_000, price=150)])  # mv=1500, pnl=-500
        classification = classify(portfolio, _mapping(), _equivalents())
        target = {"US": D("0.85"), "Bonds": D("0.15")}
        allocation = compute_allocation_state(
            portfolio, _mapping(), classification, target, _config(),
        )
        # Synthetic result: one harvest sell on lot 0, marked as "harvest",
        # but symbol "ACME" is in consolidations → should be retagged.
        result = _consol_result(
            stock_harvests=(LotAction(
                lot_idx=0, symbol="ACME", action="harvest",
                market_value=D("1500"), pnl=D("-500"), quantity=D("10"),
            ),),
            consolidations=("ACME",),
            total_losses=D("500"),
        )
        plan = assemble_plan(result, classification, allocation)
        assert isinstance(plan, TradePlan)
        assert len(plan.sells) == 1
        assert plan.sells[0].action == "consolidate"
        assert plan.cashflow_bond_floor == 0.0

    def test_threads_result_metadata_onto_the_plan(self):
        """simplification_value and verification must ride onto TradePlan —
        the edge-distribution endpoint and the CLI read them there, and a
        silently dropped field would zero the Simplification bar."""
        portfolio = _portfolio([_lot("ACME", 10, cost=2_000, price=150)])
        classification = classify(portfolio, _mapping(), _equivalents())
        target = {"US": D("0.85"), "Bonds": D("0.15")}
        allocation = compute_allocation_state(
            portfolio, _mapping(), classification, target, _config(),
        )
        result = _consol_result()
        plan = assemble_plan(result, classification, allocation)
        assert plan.simplification_value == float(result.simplification_value)
        assert plan.simplification_value == 100.0
        assert plan.verification == result.verification

    def test_consolidation_emits_gain_lot_sells(self):
        """Consolidation is executable: assemble_plan emits a sell order for
        every GAIN lot of a consolidated symbol (previously only loss lots
        arrived via stock_harvests — the phantom-consolidation bug)."""
        portfolio = _portfolio([
            _lot("ACME", 10, cost=2_000, price=150),  # mv=1500, pnl=-500 (loss)
            _lot("ACME", 5,  cost=200,   price=150),  # mv=750,  pnl=+550 (gain)
        ])
        classification = classify(portfolio, _mapping(), _equivalents())
        target = {"US": D("0.85"), "Bonds": D("0.15")}
        allocation = compute_allocation_state(
            portfolio, _mapping(), classification, target, _config(),
        )
        result = _consol_result(
            stock_harvests=(LotAction(
                lot_idx=0, symbol="ACME", action="harvest",
                market_value=D("1500"), pnl=D("-500"), quantity=D("10"),
            ),),
            consolidations=("ACME",),
            total_losses=D("500"),
            total_gains=D("550"),
        )
        plan = assemble_plan(result, classification, allocation)

        acme_sells = [s for s in plan.sells if s.symbol == "ACME"]
        # Both lots emitted, each exactly once — loss lot from stock_harvests,
        # gain lot from SymbolInfo.gaining_lots. No double emission.
        assert len(acme_sells) == 2
        assert sorted(s.lot_idx for s in acme_sells) == [0, 1]
        assert all(s.action == "consolidate" for s in acme_sells)
        # Total emitted quantity == full position: the plan actually
        # liquidates the symbol it claims to consolidate.
        assert sum(s.quantity for s in acme_sells) == 15.0
        gain_sell = next(s for s in acme_sells if s.lot_idx == 1)
        assert gain_sell.pnl == 550.0
        assert gain_sell.market_value == 750.0
        assert gain_sell.asset_class == "US"
        # Emitted PnL backs the reported totals (validate.py invariant).
        assert sum(s.pnl for s in acme_sells if s.pnl > 0) == float(result.total_gains_realized)
        assert sum(-s.pnl for s in acme_sells if s.pnl < 0) == float(result.total_losses_harvested)

    def test_non_consolidated_symbol_gain_lots_not_emitted(self):
        """Gain lots of symbols NOT being consolidated stay untouched."""
        portfolio = _portfolio([
            _lot("ACME", 10, cost=2_000, price=150),  # loss lot
            _lot("XYZ",  5,  cost=200,   price=150),  # gain lot, different symbol
        ])
        classification = classify(portfolio, _mapping(), _equivalents())
        target = {"US": D("0.85"), "Bonds": D("0.15")}
        allocation = compute_allocation_state(
            portfolio, _mapping(), classification, target, _config(),
        )
        result = _consol_result(
            stock_harvests=(LotAction(
                lot_idx=0, symbol="ACME", action="harvest",
                market_value=D("1500"), pnl=D("-500"), quantity=D("10"),
            ),),
            consolidations=(),  # harvest only, no consolidation
            total_losses=D("500"),
        )
        plan = assemble_plan(result, classification, allocation)
        assert {s.symbol for s in plan.sells} == {"ACME"}
        assert len(plan.sells) == 1
        assert plan.sells[0].action == "harvest"


# ---------------------------------------------------------------------------
# enforce_postconditions
# ---------------------------------------------------------------------------


class TestEnforcePostconditions:
    def test_passes_for_empty_plan(self):
        plan = TradePlan(
            sells=(), buys=(),
            post_trade_allocation={},
            cashflow_bond_floor=0.0,
            net_benefit=0.0, tax_alpha=0.0,
            total_losses_harvested=0.0, total_gains_realized=0.0,
            transaction_cost=0.0,
            solver_status="optimal",
        )
        # Should not raise.
        enforce_postconditions(plan)

    def test_raises_on_wash_sale_violation(self):
        # Sell at a loss and buy the same symbol back → wash sale.
        plan = TradePlan(
            sells=(SellAction(
                symbol="VTI", asset_class="US",
                market_value=20_000.0, pnl=-1_000.0,
                lot_idx=0, action="harvest",
            ),),
            buys=(BuyAction(symbol="VTI", asset_class="US", dollars=20_000.0),),
            post_trade_allocation={"US": 20_000.0},
            cashflow_bond_floor=0.0,
            net_benefit=0.0, tax_alpha=0.0,
            total_losses_harvested=1_000.0, total_gains_realized=0.0,
            transaction_cost=0.0,
            solver_status="optimal",
        )
        with pytest.raises(PostconditionViolation) as exc_info:
            enforce_postconditions(plan)
        assert len(exc_info.value.violations) >= 1


def test_allocation_only_excludes_voluntary_tax_and_consolidation_actions(monkeypatch):
    from src.planner.optimizer import orchestrator
    from src.planner.optimizer.stages import OptimizerInputs
    book = _portfolio([_lot('ACME',10,cost=2000,price=150),_lot('VTI',100,cost=20000,price=150)])
    captured = []
    class Inspected(Exception):
        pass
    def inspect(problem,*args,**kwargs):
        captured.append(problem)
        raise Inspected()
    monkeypatch.setattr(orchestrator,'build_and_solve',inspect)
    with pytest.raises(Inspected):
        orchestrator.compute_optimal_actions(OptimizerInputs(portfolio=book,mapping=_mapping(),equivalents=_equivalents(),
            config=_config(),target_allocation={'US':D('.85'),'Bonds':D('.15')},allocation_only=True,simplification_value=150))
    problem=captured[0]
    assert not problem.stk_loss_lots
    assert not problem.etf_loss_lots
    assert not problem.symbol_infos
    assert problem.simplification_value == 150  # The price of opening a new position is unchanged.
    assert problem.allocation['US'] > 0
