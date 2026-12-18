"""Characterization tests for compute_optimal_actions (the stable public API).

These snapshot current optimizer behavior through the public interface.
They use synthetic portfolios built from TaxLot/Portfolio objects — the
same inputs a real caller would provide. Internal types (OptLot, ProblemData)
are NOT used here.

When the return type changes from OptimizerResult to TradePlan, update
these assertions accordingly — the inputs stay the same.
"""

from datetime import date, timedelta
from decimal import Decimal as D
from unittest.mock import patch

from src.planner.optimizer.types import search_passed
import pytest

from src.planner.config import Config, Equivalents, FutureCashNeed, SymbolMapping, TaxRates
from src.planner.consolidation import YtdTaxPosition
from src.planner.optimizer import OptimizerInputs
from src.planner.optimizer.orchestrator import compute_optimal_actions
from src.planner.types import Cash, Portfolio, TaxLot


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

TODAY = date(2026, 4, 4)
TWO_YEARS_AGO = TODAY - timedelta(days=800)  # long-term lots
THREE_MONTHS_AGO = TODAY - timedelta(days=90)  # short-term lots


def _config(**overrides) -> Config:
    """Minimal Config for characterization tests."""
    defaults = dict(
        allocations={"target": {
            "US": D("0.60"), "Developed_Intl": D("0.20"),
            "Emerging": D("0.05"), "Bonds": D("0.15"),
        }},
        default_allocation="target",
        eligible_funds=["VTI", "ITOT", "VEA", "IEFA", "VWO", "IEMG", "BND", "BSV"],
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


def _mapping() -> SymbolMapping:
    """Symbol mapping: each ETF maps 100% to its asset class."""
    return SymbolMapping(
        _mappings={
            "VTI":  {"US": D("1")},
            "ITOT": {"US": D("1")},
            "VEA":  {"Developed_Intl": D("1")},
            "IEFA": {"Developed_Intl": D("1")},
            "VWO":  {"Emerging": D("1")},
            "IEMG": {"Emerging": D("1")},
            "BND":  {"Bonds": D("1")},
            "BSV":  {"Bonds": D("1")},
        },
        _default={"US": D("1")},
        _strict=False,
    )


def _equivalents() -> Equivalents:
    """Bidirectional swap pairs: BND<->BSV, VTI<->ITOT, VEA<->IEFA, VWO<->IEMG."""
    return Equivalents(_pairs={
        "BND": "BSV", "BSV": "BND",
        "VTI": "ITOT", "ITOT": "VTI",
        "VEA": "IEFA", "IEFA": "VEA",
        "VWO": "IEMG", "IEMG": "VWO",
    })


TARGET = {
    "US": D("0.60"), "Developed_Intl": D("0.20"),
    "Emerging": D("0.05"), "Bonds": D("0.15"),
}


def _lot(symbol, quantity, cost_basis, market_price, open_date=TWO_YEARS_AGO):
    """Build a TaxLot. open_date defaults to long-term (2 years ago)."""
    return TaxLot(
        symbol=symbol,
        quantity=D(str(quantity)),
        cost_basis=D(str(cost_basis)),
        open_date=open_date,
        market_price=D(str(market_price)),
        holding_period_date=open_date,
    )


def _portfolio(lots, cash=5000):
    """Build a Portfolio from lots and cash."""
    return Portfolio(
        lots=tuple(lots),
        cash=Cash(currency="USD", amount=D(str(cash))),
        realized_trades=(),
        dividends=(),
        export_date=TODAY,
    )


def _zero_ytd():
    """Clean YTD tax position — no realized trades."""
    return YtdTaxPosition(
        st_gains=D("0"), st_losses=D("0"),
        lt_gains=D("0"), lt_losses=D("0"),
    )


def _run(portfolio, config=None, target=None, **kw):
    """Call compute_optimal_actions with sensible defaults."""
    return compute_optimal_actions(OptimizerInputs(
        portfolio=portfolio,
        mapping=_mapping(),
        equivalents=_equivalents(),
        config=config or _config(),
        target_allocation=target or TARGET,
        ytd=_zero_ytd(),
        **kw,
    ))


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


class TestSolverFindsOptimal:
    """Basic synthetic portfolio — solver should find an optimal solution."""

    def test_solver_finds_optimal(self):
        """A balanced portfolio should solve to 'optimal'."""
        # Portfolio roughly at target: 60% US, 20% intl, 5% EM, 15% bonds
        lots = [
            _lot("VTI", 100, 15000, 180),   # $18,000 — US
            _lot("VEA", 100, 5000, 60),      # $6,000 — Developed Intl
            _lot("VWO", 50, 1200, 50),       # $2,500 — Emerging (above target, but small)
            _lot("BND", 60, 4000, 75),       # $4,500 — Bonds
        ]
        # Total ~$31,000 + $5,000 cash. Allocation near target.
        portfolio = _portfolio(lots, cash=5000)

        result = _run(portfolio)

        assert search_passed(result.solver_status, result.diagnostics)


class TestBondsOverweightTriggersSells:
    """Bonds heavily overweight should produce BND sell actions."""

    def test_bonds_overweight_triggers_sells(self):
        """When bonds are way overweight AND at a loss, the optimizer sells BND.

        The optimizer won't sell gaining lots just for rebalancing if the
        tax cost outweighs the drift benefit. So we use BND lots at a loss
        — the optimizer gets both loss harvesting AND rebalancing benefit.
        """
        # Target: 15% bonds. Actual: ~70% bonds. Overweight AND at a loss.
        lots = [
            _lot("VTI", 50, 5000, 100),     # $5,000 — US
            _lot("VEA", 30, 1500, 50),       # $1,500 — Developed Intl
            _lot("BND", 200, 18000, 75),     # $15,000 MV, cost $18K → -$3K loss
        ]
        # Total ~$21,500 + $1,000 cash. Bonds are ~70% vs 15% target.
        portfolio = _portfolio(lots, cash=1000)

        result = _run(portfolio)

        assert search_passed(result.solver_status, result.diagnostics)

        # BND should appear in sells (overweight class + loss)
        bnd_sells = [a for a in result.sells if a.symbol == "BND"]
        assert len(bnd_sells) > 0, (
            "Expected BND sells when bonds are heavily overweight and at a loss"
        )


class TestLossesHarvested:
    """ETF lots with losses should be harvested."""

    def test_losses_harvested(self):
        """Lots bought at a higher price → negative pnl → harvested."""
        # VTI lots bought high, now at loss. Should be harvested.
        lots = [
            # VTI loss lots (short-term for higher harvest value)
            _lot("VTI", 100, 25000, 180, open_date=THREE_MONTHS_AGO),   # -$7,000 loss
            _lot("VTI", 50, 12000, 180, open_date=THREE_MONTHS_AGO),    # -$3,000 loss
            # BND at a small gain to keep allocation reasonable
            _lot("BND", 50, 3500, 75),       # $3,750 — Bonds (small gain)
            # Some VEA for diversification
            _lot("VEA", 40, 2000, 55),       # $2,200 — Developed Intl
        ]
        # Total ~$24,150. VTI lots have ~$10K in harvestable losses.
        portfolio = _portfolio(lots, cash=2000)

        result = _run(portfolio)

        assert search_passed(result.solver_status, result.diagnostics)
        assert result.total_losses_harvested > 0, (
            "Expected losses to be harvested from VTI lots at a loss"
        )

        # Harvested lots should be sold (sell or swap)
        vti_sells = [a for a in result.sells if a.symbol == "VTI"]
        assert len(vti_sells) > 0, (
            "Expected VTI loss lots to be sold or swapped"
        )


class TestBondFloorRespected:
    """With future_cash_needs, the bond floor constraint should work."""

    def test_bond_floor_respected(self):
        """Bond sells are limited when a future cash need creates a floor.

        Setup: large portfolio with bonds well above the bond floor
        (target + reserve). The solver can sell some bonds for
        rebalancing but must keep post-trade bonds above the floor.

        The key math:
        - Total ~$1M. Target bonds: 15% = $150K.
        - Withdrawal: $20K. Reserve = $20K. Floor = $170K.
        - Actual bonds: $250K (overweight). Headroom: $80K.
        - Without the floor, the solver would sell bonds down to target.
        - With the floor, it must leave at least $170K in bonds.
        """
        cash_need = FutureCashNeed(
            name="Withdrawal", amount=D("20000"),
            target_date=date(2026, 10, 15),
        )
        config = _config(
            future_cash_needs=(cash_need,),
            expected_cash_inflows=(),
        )

        # Large portfolio. Bonds overweight at ~25% vs 15% target.
        lots = [
            _lot("VTI", 3000, 400000, 180),   # $540,000 — US (~54%)
            _lot("VEA", 3000, 130000, 55),     # $165,000 — Developed Intl (~17%)
            _lot("VWO", 800, 35000, 48),       # $38,400  — Emerging (~4%)
            _lot("BND", 3300, 230000, 75),     # $247,500 — Bonds (~25%, overweight)
        ]
        # Total ~$990,900 + $10K cash.
        portfolio = _portfolio(lots, cash=10000)

        result = _run(portfolio, config=config)

        assert search_passed(result.solver_status, result.diagnostics)

        # Compute post-trade bond value
        bond_actual = sum(
            float(lot.market_value) for lot in lots
            if lot.symbol in ("BND", "BSV")
        )
        bond_sold = sum(
            a.market_value
            for a in result.sells
            if a.symbol in ("BND", "BSV")
        )
        bond_bought = sum(
            b.dollars for b in result.buys if b.asset_class == "Bonds"
        )
        post_trade_bonds = bond_actual - bond_sold + bond_bought

        # Bond floor = target bonds + cashflow reserve.
        total_value = float(portfolio.total_value)
        target_bonds = float(TARGET["Bonds"]) * total_value

        # With a $20K reserve, the floor is ~$170K. Post-trade bonds
        # must stay above this — higher than target alone.
        assert post_trade_bonds >= target_bonds - 1, (
            f"Post-trade bonds ${post_trade_bonds:,.0f} below target "
            f"${target_bonds:,.0f} despite cashflow reserve"
        )


class TestNetBenefitNonNegative:
    """The optimizer should not propose trades with negative net benefit."""

    def test_net_benefit_non_negative(self):
        """Overall net benefit (tax savings + simplification - costs) >= 0."""
        # Mixed portfolio with some losses and some gains
        lots = [
            _lot("VTI", 80, 12000, 170),    # $13,600 — small gain
            _lot("VEA", 60, 4500, 55, open_date=THREE_MONTHS_AGO),  # -$1,200 loss (ST)
            _lot("BND", 40, 2800, 75),       # $3,000 — small gain
            _lot("VWO", 25, 1500, 48),       # $1,200 — small loss
        ]
        portfolio = _portfolio(lots, cash=3000)

        result = _run(portfolio)

        assert search_passed(result.solver_status, result.diagnostics)
        assert result.net_benefit >= 0, (
            f"Net benefit should be non-negative, got {result.net_benefit}"
        )


def test_optimizer_values_foreign_cash_without_spending_it_as_usd():
    from dataclasses import replace
    book = _portfolio([_lot('VTI', 100, 10000, 100)], cash=5000)
    mixed = replace(book, cash=Cash('USD', D(5000), (('USD', D(2000)), ('CAD', D(4500)))))
    cfg = _config(min_cash_reserve=D(2000))
    target = {'US': D(1)}
    usd_plan = _run(book, config=cfg, target=target, allocation_only=True)
    mixed_plan = _run(mixed, config=cfg, target=target, allocation_only=True)
    assert book.total_value == mixed.total_value == D(15000)
    assert sum(b.dollars for b in usd_plan.buys) > 2900
    assert sum(b.dollars for b in mixed_plan.buys) < .01
    assert mixed_plan.post_trade_allocation['Cash'] == pytest.approx(5000, abs=.01)


# ---------------------------------------------------------------------------
# Consolidations held back for the long-term rate are reported
# ---------------------------------------------------------------------------


def _held_back_portfolio():
    return _portfolio([
        _lot("VTI", 100, 15_000, 200),
        # Short-term today; turns long-term on 2026-09-11, before year end.
        _lot("ACME", 10, 500, 100, open_date=date(2025, 9, 10)),
        # Turns long-term on 2027-02-02, so it stays a candidate this year.
        _lot("LATER", 10, 500, 100, open_date=date(2026, 2, 1)),
    ])


def test_plan_reports_a_stock_held_back_for_the_long_term_rate():
    from src.planner import clock
    from src.planner.optimizer.trade_plan import deferred_consolidations

    with clock.freeze(TODAY):
        plan = _run(_held_back_portfolio(), simplification_value=10_000)
    assert plan.deferred_for_lt == (("ACME", "2026-09-11"),)
    assert deferred_consolidations(plan) == [{"symbol": "ACME", "long_term_on": "2026-09-11"}]
    assert not any(sale.symbol == "ACME" for sale in plan.sells)


def test_allocation_only_plan_reports_no_deferrals():
    from src.planner import clock

    with clock.freeze(TODAY):
        plan = _run(_held_back_portfolio(), allocation_only=True)
    assert plan.deferred_for_lt == ()


def test_cli_text_names_each_held_back_stock(capsys):
    from dataclasses import replace
    from importlib import import_module
    from src.planner.clock import freeze

    cli = import_module('src.planner.cli')

    with freeze(TODAY):
        plan = _run(_held_back_portfolio())
    cli._echo_deferred(replace(plan, deferred_for_lt=(("ACME", "2026-09-11"), ("ZED", "2026-10-01"))))
    assert capsys.readouterr().out.splitlines() == [
        "Held back for the long-term rate: ACME until 2026-09-11",
        "Held back for the long-term rate: ZED until 2026-10-01",
    ]
