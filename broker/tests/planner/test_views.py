"""Tests for the views module — format functions and helpers."""

from dataclasses import dataclass, field
from datetime import date, timedelta
from decimal import Decimal

from src.planner.config import Equivalents, SymbolMapping
from src.planner.consolidation import YtdTaxPosition
from src.planner.optimizer.trade_plan import BuyAction, SellAction, TradePlan
from src.planner.views import _aggregate_sells_from_plan, _lot_method, format_moves


# ---------------------------------------------------------------------------
# _lot_method tests
# ---------------------------------------------------------------------------


def test_lot_method_full_liquidation():
    assert _lot_method(100.0, True) == "FIFO"
    assert _lot_method(-50.0, True) == "FIFO"


def test_lot_method_partial_loss():
    assert _lot_method(-50.0, False) == "Max ST Loss"


def test_lot_method_partial_gain():
    # HIFO (Highest-In, First-Out) minimizes realized gains — the
    # standard tax-efficient default. "Max LT Gain" is a niche method
    # only useful when intentionally absorbing capital losses.
    assert _lot_method(100.0, False) == "HIFO"


# ---------------------------------------------------------------------------
# _aggregate_sells_from_plan tests
# ---------------------------------------------------------------------------


@dataclass
class _StubLot:
    symbol: str
    quantity: Decimal
    open_date: date = field(default_factory=lambda: date(2020, 1, 1))
    holding_period_date: date = date(2020, 1, 1)
    lot_id: str | None = None
    cost_basis: Decimal = Decimal(100)


@dataclass
class _StubPortfolio:
    lots: list
    export_date: date = date(2026, 9, 3)
    price_as_of: str = '2026-09-03'
    data_warnings: tuple = ()


def _make_plan(sells: list[SellAction], buys: list[BuyAction] | None = None) -> TradePlan:
    return TradePlan(
        sells=tuple(sells),
        buys=tuple(buys or ()),
        post_trade_allocation={},
        cashflow_bond_floor=0.0,
        net_benefit=0.0,
        tax_alpha=0.0,
        total_losses_harvested=0.0,
        total_gains_realized=0.0,
        transaction_cost=0.0,
        solver_status="optimal",
    )


def test_aggregate_sells_full_liquidation_via_sell_action():
    """Selling all lots of a symbol via action='sell' (not 'consolidate')
    must mark is_full_liquidation=True. Real-world: BND wholesale exit on
    May 1, 2026 — full position liquidated via 'sell' action; previously
    miscategorized as partial because the action label was the only
    signal used."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("BND", Decimal("60")),
        _StubLot("BND", Decimal("40")),
    ])
    plan = _make_plan([
        SellAction("BND", "Bonds", market_value=4400.0, pnl=-100.0,
                   lot_idx=0, action="sell"),
        SellAction("BND", "Bonds", market_value=2900.0, pnl=-50.0,
                   lot_idx=1, action="sell"),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio)
    assert agg["BND"].quantity == 100.0
    assert agg["BND"].is_full_liquidation is True


def test_aggregate_sells_partial_liquidation():
    """Selling some but not all lots of a symbol must leave
    is_full_liquidation=False, regardless of action label."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("MCD", Decimal("30")),
        _StubLot("MCD", Decimal("20")),
        _StubLot("MCD", Decimal("10")),  # not sold
    ])
    plan = _make_plan([
        SellAction("MCD", "US", market_value=8800.0, pnl=-200.0,
                   lot_idx=0, action="sell"),
        SellAction("MCD", "US", market_value=5800.0, pnl=-130.0,
                   lot_idx=1, action="sell"),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio)
    assert agg["MCD"].quantity == 50.0
    assert agg["MCD"].is_full_liquidation is False


def test_aggregate_sells_consolidate_tag_not_trusted_for_full():
    """is_full_liquidation is quantity-driven: a PARTIAL sell tagged
    'consolidate' is NOT a full liquidation. (Updated for executable
    consolidation — consolidations now emit sells for every lot, so they
    satisfy the quantity test on their own; the action label is no longer
    trusted as a full-exit signal.)"""
    portfolio = _StubPortfolio(lots=[
        _StubLot("DOC", Decimal("13")),
    ])
    plan = _make_plan([
        SellAction("DOC", "US", market_value=200.0, pnl=-5.0,
                   lot_idx=0, action="consolidate", quantity=6.0),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio)
    assert agg["DOC"].is_full_liquidation is False


def test_aggregate_sells_consolidate_full_by_quantity():
    """A consolidation that emits sells for every lot passes the quantity
    test and is marked full — no reliance on the action tag."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("DOC", Decimal("13")),
        _StubLot("DOC", Decimal("7")),
    ])
    plan = _make_plan([
        SellAction("DOC", "US", market_value=200.0, pnl=-5.0,
                   lot_idx=0, action="consolidate", quantity=13.0),
        SellAction("DOC", "US", market_value=110.0, pnl=15.0,
                   lot_idx=1, action="consolidate", quantity=7.0),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio)
    assert agg["DOC"].quantity == 20.0
    assert agg["DOC"].is_full_liquidation is True


# ---------------------------------------------------------------------------
# Wash sale awareness — warnings on SellAgg
# ---------------------------------------------------------------------------


_TODAY = date(2026, 5, 1)


def test_warning_recent_lot_at_loss():
    """Selling a lot purchased within 30 days at a loss is a wash sale
    risk per IRS rules. Surface as 'recent_lot_30d' warning."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("BND", Decimal("100"), open_date=_TODAY - timedelta(days=20)),
    ])
    plan = _make_plan([
        SellAction("BND", "Bonds", market_value=7300.0, pnl=-100.0,
                   lot_idx=0, action="sell"),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio, as_of=_TODAY)
    assert "recent_lot_30d" in agg["BND"].warnings


def test_no_warning_recent_lot_at_gain():
    """A recent lot sold at a gain doesn't trigger wash sale rules
    (rule applies only to loss sells)."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("VTI", Decimal("100"), open_date=_TODAY - timedelta(days=10)),
    ])
    plan = _make_plan([
        SellAction("VTI", "US", market_value=35000.0, pnl=500.0,
                   lot_idx=0, action="sell"),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio, as_of=_TODAY)
    assert "recent_lot_30d" not in agg["VTI"].warnings


def test_no_warning_old_lot_at_loss():
    """A loss on a lot purchased >30 days ago is not a wash sale."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("BND", Decimal("100"), open_date=_TODAY - timedelta(days=60)),
    ])
    plan = _make_plan([
        SellAction("BND", "Bonds", market_value=7300.0, pnl=-100.0,
                   lot_idx=0, action="sell"),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio, as_of=_TODAY)
    assert "recent_lot_30d" not in agg["BND"].warnings


def test_warning_ibkr_equivalent_swap():
    """When the buy basket includes the equivalents.yaml swap target for
    a sold symbol (e.g. selling BND while buying BSV), surface
    'ibkr_equivalent_swap' — IBKR's automated detection often flags this
    as substantially identical even when IRS rules disagree. Real
    incident: May 1, 2026 BND→BSV swap, $8K of harvested losses
    disallowed by IBKR's 1099-B."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("BND", Decimal("100"), open_date=_TODAY - timedelta(days=60)),
    ])
    plan = _make_plan(
        sells=[SellAction("BND", "Bonds", market_value=7300.0, pnl=-100.0,
                          lot_idx=0, action="sell")],
        buys=[BuyAction("BSV", "Bonds", dollars=7000.0)],
    )
    equivalents = Equivalents(_pairs={"BND": "BSV", "BSV": "BND"})
    agg = _aggregate_sells_from_plan(plan, portfolio, equivalents=equivalents,
                                     as_of=_TODAY)
    assert "ibkr_equivalent_swap" in agg["BND"].warnings


def test_no_warning_when_no_equivalent_in_buys():
    """If the buy basket doesn't include the sold symbol's equivalent,
    no IBKR-flag warning."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("BND", Decimal("100"), open_date=_TODAY - timedelta(days=60)),
    ])
    plan = _make_plan(
        sells=[SellAction("BND", "Bonds", market_value=7300.0, pnl=-100.0,
                          lot_idx=0, action="sell")],
        buys=[BuyAction("VTI", "US", dollars=7000.0)],
    )
    equivalents = Equivalents(_pairs={"BND": "BSV", "BSV": "BND"})
    agg = _aggregate_sells_from_plan(plan, portfolio, equivalents=equivalents,
                                     as_of=_TODAY)
    assert "ibkr_equivalent_swap" not in agg["BND"].warnings


def test_warnings_default_empty_when_called_without_optional_args():
    """Backward compatibility — callers that pre-date the warning
    additions (no equivalents, no as_of) get empty warnings."""
    portfolio = _StubPortfolio(lots=[
        _StubLot("BND", Decimal("100"), open_date=_TODAY - timedelta(days=10)),
    ])
    plan = _make_plan([
        SellAction("BND", "Bonds", market_value=7300.0, pnl=-100.0,
                   lot_idx=0, action="sell"),
    ])
    agg = _aggregate_sells_from_plan(plan, portfolio)
    assert agg["BND"].warnings == ()


# ---------------------------------------------------------------------------
# format_moves — remaining_stock_count
# ---------------------------------------------------------------------------


@dataclass
class _StubConfig:
    facts = None
    """Just the config attributes format_moves reads."""
    loss_carryforward_st: Decimal = Decimal("0")
    loss_carryforward_lt: Decimal = Decimal("0")


_ZERO_YTD = YtdTaxPosition(
    st_gains=Decimal("0"), st_losses=Decimal("0"),
    lt_gains=Decimal("0"), lt_losses=Decimal("0"),
)


def test_remaining_stock_count_subtracts_only_eliminated_unmapped_symbols():
    """remaining_stock_count decrements only for unmapped symbols the plan
    truly eliminates (full liquidation by quantity). A partial sell tagged
    'consolidate' does not count, and a fully liquidated mapped ETF must
    not decrement the stock count. (Updated for executable consolidation —
    the tag is no longer trusted; quantity is.)"""
    portfolio = _StubPortfolio(lots=[
        _StubLot("ACME", Decimal("10")),   # unmapped stock, 2 lots
        _StubLot("ACME", Decimal("5")),
        _StubLot("XYZ", Decimal("20")),    # unmapped stock, partial sell
        _StubLot("VWO", Decimal("30")),    # mapped ETF, fully sold
    ])
    mapping = SymbolMapping(
        _mappings={"VWO": {"Intl": Decimal("1")}},
        _default={"US": Decimal("1")},
        _strict=False,
    )
    plan = _make_plan([
        # ACME: consolidation emits every lot → truly eliminated.
        SellAction("ACME", "US", market_value=1500.0, pnl=-500.0,
                   lot_idx=0, action="consolidate", quantity=10.0),
        SellAction("ACME", "US", market_value=750.0, pnl=550.0,
                   lot_idx=1, action="consolidate", quantity=5.0),
        # XYZ: partial sell tagged 'consolidate' → NOT eliminated.
        SellAction("XYZ", "US", market_value=400.0, pnl=-50.0,
                   lot_idx=2, action="consolidate", quantity=5.0),
        # VWO: full liquidation, but it's a mapped ETF → not a stock.
        SellAction("VWO", "Intl", market_value=1200.0, pnl=100.0,
                   lot_idx=3, action="sell", quantity=30.0),
    ])
    moves = format_moves(plan, portfolio, buy_orders=[], mapping=mapping,
                         config=_StubConfig(), ytd=_ZERO_YTD)
    stats = moves["harvest_stats"]
    # Unmapped symbols: ACME, XYZ.
    assert stats["stock_count"] == 2
    # Only ACME is truly eliminated → 2 - 1 = 1.
    assert stats["remaining_stock_count"] == 1
