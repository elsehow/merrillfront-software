"""Tests for build_acb_pools_exact — the full-history CAD ACB replay.

Independently authored share counts, prices and FX with injected splits; no network.
"""

from datetime import date
from decimal import Decimal

from src.planner.acb_reset import AcbReset, ResetPosition
from src.planner.canadian_tax import build_acb_pools_exact
from src.planner.trade_history import HistoricalSale
from src.planner.types import TaxLot

AS_OF = date(2022, 1, 15)
FX = {
    AS_OF: Decimal("1.25"),
    date(2022, 6, 1): Decimal("1.50"),
    date(2023, 6, 1): Decimal("1.20"),
    date(2024, 11, 1): Decimal("1.40"),
    date(2025, 6, 2): Decimal("1.30"),
}

RESET = AcbReset(
    as_of=AS_OF,
    positions={
        "EXAMPLE": ResetPosition(shares=Decimal("120"), fmv_usd=Decimal("40")),
        "SPLIT": ResetPosition(shares=Decimal("60"), fmv_usd=Decimal("20")),
        "BRK.B": ResetPosition(shares=Decimal("5"), fmv_usd=Decimal("30")),
    },
)


def _sale(symbol="EXAMPLE", sale_date=date(2023, 6, 1), qty="10",
          proceeds="2000", cost="1500", open_date=AS_OF, account="example-account"):
    return HistoricalSale(
        symbol=symbol, sale_date=sale_date, quantity=Decimal(qty),
        proceeds_usd=Decimal(proceeds), cost_usd=Decimal(cost),
        open_date=open_date, account=account, source_file="test",
    )


def _lot(symbol, quantity, cost_basis, open_date):
    return TaxLot(
        symbol=symbol, quantity=Decimal(quantity),
        cost_basis=Decimal(cost_basis), open_date=open_date,
        market_price=Decimal("100"), holding_period_date=open_date,
    )


def test_seed_sale_gain_measured_from_fmv():
    """Selling seeded shares: gain vs deemed FMV at reset FX, not US basis."""
    s = _sale(qty="10", proceeds="2000", cost="500", open_date=date(2020, 1, 2))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    expected = (Decimal("2000") * Decimal("1.20")
                - Decimal("10") * Decimal("40") * Decimal("1.25"))
    assert r.net_for_year(2023) == expected
    assert r.pools["EXAMPLE"].total_shares == Decimal("110")
    assert not r.incidents


def test_pre_residency_sales_excluded():
    s = _sale(sale_date=date(2022, 1, 1), open_date=date(2021, 5, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert r.yearly == {}
    assert r.pools["EXAMPLE"].total_shares == Decimal("120")


def test_post_reset_buy_blends_into_average():
    """ACB is a pooled average: post-reset buy at a different price shifts
    the per-share cost for every later sale."""
    buy_then_sell = _sale(
        qty="5", proceeds="1000", cost="800", open_date=date(2022, 6, 1),
        sale_date=date(2023, 6, 1),
    )
    r = build_acb_pools_exact(RESET, [buy_then_sell], [], FX)
    seed_cad = Decimal("120") * Decimal("40") * Decimal("1.25")
    buy_cad = Decimal("800") * Decimal("1.50")
    avg = (seed_cad + buy_cad) / Decimal("125")
    expected = Decimal("1000") * Decimal("1.20") - Decimal("5") * avg
    assert r.net_for_year(2023) == expected
    assert r.pools["EXAMPLE"].total_shares == Decimal("120")


def test_various_in_snapshot_covered_by_seed():
    s = _sale(qty="20", proceeds="3600", cost="3000", open_date=None)
    r = build_acb_pools_exact(RESET, [s], [], FX)
    # No synthesized buy: pool went 120 -> 100, cost measured off the seed.
    assert r.pools["EXAMPLE"].total_shares == Decimal("100")
    assert not r.incidents


def test_various_not_in_snapshot_synthesized_at_sale_date():
    """An invented post-reset position with aggregated acquisition:
    buy synthesized at the sale date, contemporaneous FX both sides."""
    s = _sale(symbol="NEW", qty="12", proceeds="240",
              cost="300", open_date=None, sale_date=date(2023, 6, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    expected = (Decimal("240") - Decimal("300")) * Decimal("1.20")
    assert r.net_for_year(2023) == expected
    assert abs(r.pools["NEW"].total_shares) < Decimal("0.0001")


def test_dated_pre_reset_leg_missing_recorded_as_unseeded():
    """An invented spinoff retaining a pre-reset acquisition date:
    recorded for review, entered at US basis, replay continues."""
    s = _sale(symbol="SPIN", qty="0.2", proceeds="5", cost="4",
              open_date=date(2021, 7, 26), sale_date=date(2022, 6, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert len(r.unseeded) == 1
    u = r.unseeded[0]
    assert u.symbol == "SPIN" and u.cost_usd == Decimal("4")
    # Buy at US basis (open-date FX = nearest prior = as_of 1.25 here).
    expected = (Decimal("5") * Decimal("1.50")
                - Decimal("4") * Decimal("1.25"))
    assert r.net_for_year(2022) == expected
    assert not r.incidents


def test_split_restates_pool_units():
    """Invented 2:1 split between seed and sale: the sale is recorded in
    post-split units and must consume post-split pool shares."""
    split = {"SPLIT": [(date(2024, 10, 10), Decimal("2"))]}
    s = _sale(symbol="SPLIT", qty="120", proceeds="3000", cost="1200",
              open_date=None, sale_date=date(2024, 11, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX, split_events=split)
    seed_cad = Decimal("60") * Decimal("20") * Decimal("1.25")
    expected = Decimal("3000") * Decimal("1.40") - seed_cad  # full position
    assert r.net_for_year(2024) == expected
    assert abs(r.pools["SPLIT"].total_shares) < Decimal("0.0001")
    assert not r.incidents


def test_various_oversell_synthesizes_shortfall_at_row_cost():
    """An aggregated row selling more than the seed (hidden
    post-reset buys, e.g. DRIP). The shortfall enters just-in-time at the
    row's proportional US cost; no incident, pool lands at zero."""
    s = _sale(symbol="EXAMPLE", qty="125", proceeds="8000", cost="5000",
              open_date=None, sale_date=date(2023, 6, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert not r.incidents
    seed_cad = Decimal("120") * Decimal("40") * Decimal("1.25")
    jit_cad = Decimal("5") * (Decimal("5000") / Decimal("125")) * Decimal("1.20")
    expected = Decimal("8000") * Decimal("1.20") - seed_cad - jit_cad
    assert r.net_for_year(2023) == expected
    assert abs(r.pools["EXAMPLE"].total_shares) < Decimal("0.0001")


def test_dated_oversell_still_records_incident():
    """A DATED row overselling the pool has no aggregate cost to lean on:
    the shortfall stays a hard incident, costed at the pool average."""
    s = _sale(symbol="EXAMPLE", qty="125", proceeds="8000", cost="5000",
              open_date=date(2020, 1, 2), sale_date=date(2023, 6, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert len(r.incidents) == 1
    assert r.incidents[0].shortfall_shares == Decimal("5")
    assert r.pools["EXAMPLE"].total_shares == Decimal("-5")


def test_notation_variants_share_one_pool():
    """IBKR "BRK B" sale draws down the "BRK.B"-keyed seed."""
    s = _sale(symbol="BRK B", qty="5", proceeds="2500", cost="1600",
              open_date=date(2020, 5, 1), sale_date=date(2023, 6, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert r.pools["BRK-B"].total_shares == Decimal("0")
    assert not r.incidents


def test_surviving_post_reset_lot_enters_pool():
    lot = _lot("EXAMPLE", "10", "1700", date(2022, 6, 1))
    r = build_acb_pools_exact(RESET, [], [lot], FX)
    assert r.pools["EXAMPLE"].total_shares == Decimal("130")
    seed = Decimal("120") * Decimal("40") * Decimal("1.25")
    assert r.pools["EXAMPLE"].total_cad_cost == seed + Decimal("1700") * Decimal("1.50")


def test_yearly_buckets_split_gains_and_losses():
    sales = [
        _sale(qty="10", proceeds="2500", cost="1", sale_date=date(2023, 6, 1),
              open_date=None),
        _sale(qty="10", proceeds="100", cost="1", sale_date=date(2025, 6, 2),
              open_date=None),
    ]
    r = build_acb_pools_exact(RESET, sales, [], FX)
    g23, l23 = r.yearly[2023]
    g25, l25 = r.yearly[2025]
    assert g23 > 0 and l23 == 0
    assert g25 == 0 and l25 < 0


def test_reset_day_spinoff_is_a_post_reset_buy():
    """Shares dated exactly as_of but absent from the snapshot (an invented
    spinoff) enter at allocated basis, not via the seed and not an error."""
    s = _sale(symbol="SPIN", qty="0.1", proceeds="2.50", cost="2.00",
              open_date=AS_OF, sale_date=date(2022, 6, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    expected = (Decimal("2.50") * Decimal("1.50")
                - Decimal("2.00") * Decimal("1.25"))
    assert r.net_for_year(2022) == expected
    assert not r.incidents


def test_buy_leg_quoted_in_sale_units_converts_at_open():
    """An invented lot bought pre-split, sold post-split. The 1099 quotes
    the lot in post-split units; the buy must land in open-date units so
    the split event scales it exactly once."""
    reset = AcbReset(as_of=AS_OF, positions={})
    split = {"SPLIT_BUY": [(date(2024, 6, 10), Decimal("10"))]}
    s = _sale(symbol="SPLIT_BUY", qty="100", proceeds="12000", cost="4000",
              open_date=date(2023, 6, 1), sale_date=date(2024, 11, 1))
    r = build_acb_pools_exact(reset, [s], [], FX, split_events=split)
    # Buy lands as 10 pre-split shares, split makes 100, sale takes 100.
    assert abs(r.pools["SPLIT_BUY"].total_shares) < Decimal("0.0001")
    expected = (Decimal("12000") * Decimal("1.40")
                - Decimal("4000") * Decimal("1.20"))
    assert r.net_for_year(2024) == expected
    assert not r.incidents


def test_current_lot_quoted_in_today_units_converts_at_open():
    """IBKR restates held lots to today's units; a lot opened before a
    split must enter the pool in open-date units (an invented split)."""
    reset = AcbReset(as_of=AS_OF, positions={})
    split = {"SPLIT_HELD": [(date(2026, 6, 12), Decimal("10"))]}
    lot = _lot("SPLIT_HELD", "60", "5400", date(2025, 6, 2))  # 60 today = 6 then
    r = build_acb_pools_exact(reset, [], [lot], FX, split_events=split)
    assert r.pools["SPLIT_HELD"].total_shares == Decimal("60")  # 6 x 10
    assert r.pools["SPLIT_HELD"].total_cad_cost == Decimal("5400") * Decimal("1.30")
