"""IRC §1091's after-side: losses IBKR already disallowed, and buys that would
disallow a loss realized inside the last 30 days.

Before these fixes the loader dropped IBKR's wash-adjustment rows (the YTD
position counted a loss sitting in replacement-lot basis as deductible)
and nothing in the
pipeline looked at realized loss sales when choosing what to buy.
"""

from datetime import date, timedelta
from decimal import Decimal as D

from src.planner.optimizer.types import search_passed
from src.planner import clock
from src.planner.consolidation import compute_ytd_tax_position
from src.planner.loader import load_portfolio
from src.planner.optimizer import OptimizerInputs
from src.planner.optimizer.orchestrator import compute_optimal_actions
from src.planner.optimizer.trade_plan import BuyAction, TradePlan
from src.planner.optimizer.validate import validate_plan
from src.planner.types import Cash, Portfolio, RealizedTrade
from src.planner.wash import symbols_with_recent_loss_sales
from tests.planner.test_symbol_level_buys import (
    TODAY, _config, _equivalents, _lot, _mapping, _zero_ytd,
)

_POSITIONS = (
    '"CurrencyPrimary","EndingCash","EndingCashSecurities","EndingCashCommodities"\n'
    '"USD","1000","1000","0"\n'
    '"Symbol","Quantity","CostBasisMoney","MarkPrice","OpenDateTime","HoldingPeriodDateTime"\n'
    '"VTI","10","3444.50","330.00","20260401;093000","20260206;093000"\n'
)
_HEADER = (
    '"Symbol","TradeID","TradeDate","Quantity","TradePrice","Proceeds","IBCommission",'
    '"IBCommissionCurrency","Open/CloseIndicator","CostBasis","FifoPnlRealized","OpenDateTime"\n'
)


def _realized_csv(open_date: str) -> str:
    return (
        _HEADER
        # trade-level close (TradeID, no open date): a duplicate of the lot row
        + '"VTI","1","20260331","-10","318.95","3189.50","-1.00","USD","C","-4189.50","-1000.00",""\n'
        # lot-level close: the row the loader keeps
        + f'"VTI","","20260331","10","318.95","","","","C","4189.50","-1000.00","{open_date};1"\n'
        # replacement buy carrying the disallowed loss (IBKR's wash adjustment)
        + '"VTI","2","20260401","10","323.15","-3231.50","-1.00","USD","O","3231.50","600.00",""\n'
        # an ordinary opening trade: no realized figure, not an adjustment
        + '"VEA","3","20260401","5","64.95","-324.75","-1.00","USD","O","324.75","0",""\n'
    )


def _load(tmp_path, open_date="20260206"):
    (tmp_path / "positions.csv").write_text(_POSITIONS)
    (tmp_path / "realized.csv").write_text(_realized_csv(open_date))
    return load_portfolio(tmp_path / "positions.csv", tmp_path / "realized.csv")


class TestLoaderWashAdjustments:
    def test_disallowed_loss_is_kept_and_added_back(self, tmp_path):
        p = _load(tmp_path)
        assert [t.realized_pnl for t in p.realized_trades] == [D("-1000.00")]
        assert len(p.wash_adjustments) == 1
        adj = p.wash_adjustments[0]
        assert (adj.symbol, adj.date, adj.amount) == ("VTI", date(2026, 4, 1), D("600.00"))
        assert adj.long_term is False
        ytd = compute_ytd_tax_position(p.realized_trades, p.wash_adjustments)
        assert ytd.net_st == D("-400.00")
        assert ytd.net_lt == 0

    def test_adjustment_takes_character_of_the_loss_it_reverses(self, tmp_path):
        p = _load(tmp_path, open_date="20240101")  # the reversed loss was LT
        assert p.wash_adjustments[0].long_term is True
        ytd = compute_ytd_tax_position(p.realized_trades, p.wash_adjustments)
        assert ytd.net_lt == D("-400.00")
        assert ytd.net_st == 0

    def test_ytd_without_adjustments_is_unchanged(self, tmp_path):
        p = _load(tmp_path)
        assert compute_ytd_tax_position(p.realized_trades).net_total == D("-1000.00")


def _trade(symbol, days_ago, pnl, as_of):
    when = as_of - timedelta(days=days_ago)
    return RealizedTrade(symbol=symbol, trade_date=when, quantity=D("10"),
                         realized_pnl=D(str(pnl)), cost_basis=D("1000"),
                         open_date=when - timedelta(days=400))


class TestRecentLossSales:
    def test_only_losses_inside_the_window(self):
        as_of = date(2026, 9, 1)
        trades = (
            _trade("VTI", 10, -500, as_of),   # loss, inside
            _trade("VEA", 40, -500, as_of),   # loss, outside
            _trade("VWO", 5, 800, as_of),     # gain, inside
            _trade("BND", 30, -1, as_of),     # loss, on the boundary
        )
        assert symbols_with_recent_loss_sales(trades, as_of=as_of) == frozenset({"VTI", "BND"})

    def test_validator_flags_a_blocked_buy(self):
        plan = TradePlan(
            sells=(), buys=(BuyAction(symbol="VTI", asset_class="US", dollars=5000.0),),
            post_trade_allocation={"US": 5000.0}, cashflow_bond_floor=0.0,
            net_benefit=0.0, tax_alpha=0.0, total_losses_harvested=0.0,
            total_gains_realized=0.0, transaction_cost=0.0, solver_status="optimal",
        )
        assert validate_plan(plan) == []
        kinds = [v.kind for v in validate_plan(plan, blocked_buys=frozenset({"VTI"}))]
        assert kinds == ["wash_sale"]

    def test_orchestrator_routes_around_a_recent_loss_sale(self):
        """VTI was sold at a loss 10 days ago; US is underweight and there is
        cash to deploy. The plan must not buy VTI back — ITOT takes the buy."""
        lots = [
            _lot("VTI", 50, 5000, 180),   # $9,000 US — far under the 60% target
            # a wash-restricted VTI loss lot: unsellable (C2), and it is what
            # brings ITOT into the buy universe as VTI's swap target
            _lot("VTI", 10, 2200, 180, open_date=TODAY - timedelta(days=5)),
            _lot("VEA", 100, 4000, 55),
            _lot("VWO", 30, 1000, 48),
            # Bonds overweight (>20% relative) so rebal lots exist: the
            # drift penalty is only built when they do, and without it the
            # cash-drag nudge alone cannot justify opening a ticker.
            _lot("BND", 300, 21000, 75),
        ]
        portfolio = Portfolio(
            lots=tuple(lots), cash=Cash(currency="USD", amount=D("20000")),
            realized_trades=(_trade("VTI", 10, -800, TODAY),),
            dividends=(), export_date=TODAY,
        )
        with clock.freeze(TODAY):
            plan = compute_optimal_actions(OptimizerInputs(
                portfolio=portfolio, mapping=_mapping(), equivalents=_equivalents(),
                config=_config(), target_allocation={
                    "US": D("0.60"), "Developed_Intl": D("0.20"),
                    "Emerging": D("0.05"), "Bonds": D("0.15")},
                ytd=_zero_ytd(),
            ))
        assert search_passed(plan.solver_status, plan.diagnostics)
        us_buys = {b.symbol for b in plan.buys if b.asset_class == "US"}
        assert us_buys, "expected the cash to be deployed into US"
        assert "VTI" not in us_buys
        assert us_buys == {"ITOT"}
