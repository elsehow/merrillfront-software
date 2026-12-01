"""Tests for the ACB deemed-acquisition reset (ITA 128.1(1)).

Covers the snapshot loader, the pre-reset cost substitution in the ACB
replay (FMV x reset-date FX instead of US basis), split-factor
restatement, and the loud-failure guard for pre-reset holdings missing
from the snapshot. All fixtures are synthetic — no network, injected FX
and split factors.
"""

from datetime import date
from decimal import Decimal
from pathlib import Path

import pytest

from src.planner.acb_reset import AcbReset, ResetPosition, load_acb_reset
from src.planner.canadian_tax import (
    AcbResetGapError,
    build_acb_pools,
    compute_canadian_gains,
)
from src.planner.types import Cash, Portfolio, RealizedTrade, TaxLot

AS_OF = date(2022, 1, 15)
# Distinct rates on either side of the reset so a wrong-date FX lookup
# shows up as a wrong number, not a coincidence.
FX = {
    date(2020, 3, 13): Decimal("1.20"),
    AS_OF: Decimal("1.25"),
    date(2025, 6, 1): Decimal("1.50"),
    date(2026, 3, 15): Decimal("1.30"),
}

RESET = AcbReset(
    as_of=AS_OF,
    positions={
        "EXAMPLE": ResetPosition(shares=Decimal("120"), fmv_usd=Decimal("40")),
        "SPLIT": ResetPosition(shares=Decimal("60"), fmv_usd=Decimal("20")),
    },
)


def _lot(symbol, quantity, cost_basis, open_date, market_price=Decimal("100")):
    return TaxLot(
        symbol=symbol, quantity=Decimal(quantity),
        cost_basis=Decimal(cost_basis), open_date=open_date,
        market_price=market_price, holding_period_date=open_date,
    )


def _portfolio(lots=(), realized_trades=()):
    return Portfolio(
        lots=tuple(lots), cash=Cash(currency="USD", amount=Decimal("0")),
        realized_trades=tuple(realized_trades), dividends=(),
        export_date=date(2026, 3, 30),
    )


# ---------------------------------------------------------------------------
# Loader
# ---------------------------------------------------------------------------


def test_load_missing_file_returns_none(tmp_path):
    assert load_acb_reset(tmp_path / "nope.yaml") is None


def test_load_roundtrip(tmp_path):
    p = tmp_path / "acb_reset.yaml"
    p.write_text(
        "as_of: 2022-01-15\n"
        "positions:\n"
        "  EXAMPLE: {shares: 120, fmv_usd: 40}\n"
        "  FRACTIONAL: {shares: 12.3456789, fmv_usd: 25}\n"
    )
    reset = load_acb_reset(p)
    assert reset.as_of == AS_OF
    assert "EXAMPLE" in reset and "FRACTIONAL" in reset and "ZZZ" not in reset
    # Full precision survives the str->Decimal path.
    assert reset.positions["FRACTIONAL"].shares == Decimal("12.3456789")


def test_private_snapshot_loads_and_reconciles():
    """Private accounting evidence is an explicit, independently supplied check."""
    import os
    from src.planner.runtime import config_dir
    if os.environ.get('IBKR_PRIVATE_VALIDATION') != '1':
        pytest.skip('Requires explicitly configured private accounting evidence')
    reset = load_acb_reset(config_dir() / 'acb_reset.yaml')
    assert reset is not None
    assert reset.as_of == date.fromisoformat(os.environ['IBKR_PRIVATE_ACB_EXPECTED_DATE'])
    expected = Decimal(os.environ['IBKR_PRIVATE_ACB_EXPECTED_TOTAL'])
    total = sum(p.shares * p.fmv_usd for p in reset.positions.values())
    assert abs(total - expected) < Decimal('0.01')


# ---------------------------------------------------------------------------
# deemed_cost_usd
# ---------------------------------------------------------------------------


def test_deemed_cost_split_invariant():
    # 60 reset-date SPLIT shares became 120 post-split shares; total deemed
    # cost must be identical either way.
    pre_split = RESET.deemed_cost_usd("SPLIT", Decimal("60"))
    post_split = RESET.deemed_cost_usd("SPLIT", Decimal("120"), Decimal("2"))
    assert pre_split == post_split == Decimal("60") * Decimal("20")


def test_deemed_cost_unknown_symbol_raises():
    with pytest.raises(KeyError):
        RESET.deemed_cost_usd("ZZZ", Decimal("1"))


# ---------------------------------------------------------------------------
# Pool seeding via the replay
# ---------------------------------------------------------------------------


def test_pre_reset_lot_enters_pool_at_fmv_and_reset_fx():
    # US basis $500 would be wrong twice over: wrong dollars AND wrong FX
    # date. Deemed: 10 sh x $40 x 1.25 (reset-date rate).
    lot = _lot("EXAMPLE", "10", "500", date(2020, 3, 13))
    pools = build_acb_pools(_portfolio([lot]), (), FX, reset=RESET)
    expected = Decimal("10") * Decimal("40") * Decimal("1.25")
    assert pools["EXAMPLE"].total_cad_cost == expected


def test_post_reset_lot_keeps_us_basis_at_open_date_fx():
    lot = _lot("EXAMPLE", "10", "1500", date(2025, 6, 1))
    pools = build_acb_pools(_portfolio([lot]), (), FX, reset=RESET)
    assert pools["EXAMPLE"].total_cad_cost == Decimal("1500") * Decimal("1.50")


def test_split_factor_restates_per_share_fmv():
    # 120 current-unit shares of SPLIT (post 2:1) opened pre-reset: deemed
    # cost is 120 x (20 / 2) x fx(as_of) — i.e. the original 60 shares'
    # FMV, not double it.
    lot = _lot("SPLIT", "120", "600", date(2020, 3, 13))
    pools = build_acb_pools(
        _portfolio([lot]), (), FX, reset=RESET,
        split_factors={"SPLIT": Decimal("2")},
    )
    expected = Decimal("120") * Decimal("20") / 2 * Decimal("1.25")
    assert pools["SPLIT"].total_cad_cost == expected


def test_pre_reset_symbol_missing_from_snapshot_raises():
    lot = _lot("MSFT", "5", "800", date(2021, 5, 1))
    with pytest.raises(AcbResetGapError, match="MSFT"):
        build_acb_pools(_portfolio([lot]), (), FX, reset=RESET)


def test_no_reset_preserves_old_behavior():
    lot = _lot("MSFT", "5", "800", date(2020, 3, 13))
    pools = build_acb_pools(_portfolio([lot]), (), FX)
    assert pools["MSFT"].total_cad_cost == Decimal("800") * Decimal("1.20")


# ---------------------------------------------------------------------------
# Realized-trade gains through the reset
# ---------------------------------------------------------------------------


def test_realized_gain_uses_deemed_acb():
    """Selling pre-reset shares: CA gain measured off FMV at reset, in CAD.

    10 EXAMPLE bought 2020 for $500 (US basis), deemed-acquired at $40,
    sold 2026-03-15 for $2000. US gain: $1500. CA gain: proceeds x 1.30
    minus 10 x 40 x 1.25 using the independent reset price and FX.
    """
    trade = RealizedTrade(
        symbol="EXAMPLE", trade_date=date(2026, 3, 15), quantity=Decimal("10"),
        realized_pnl=Decimal("1500"), cost_basis=Decimal("500"),
        open_date=date(2020, 3, 13),
    )
    view = compute_canadian_gains(
        (trade,), FX, portfolio=_portfolio([], [trade]), reset=RESET,
    )
    proceeds_cad = Decimal("2000") * Decimal("1.30")
    deemed_cad = Decimal("10") * Decimal("40") * Decimal("1.25")
    assert view.net_cad_gain == proceeds_cad - deemed_cad
    # And it differs materially from the US-basis measure.
    us_basis_cad = Decimal("500") * Decimal("1.20")
    assert view.net_cad_gain != proceeds_cad - us_basis_cad


def test_symbol_notation_insensitive_lookup():
    """IBKR "BRK B", statements "BRK.B", yfinance "BRK-B" — one security."""
    reset = AcbReset(
        as_of=AS_OF,
        positions={"BRK.B": ResetPosition(shares=Decimal("5"),
                                          fmv_usd=Decimal("30"))},
    )
    for spelling in ("BRK B", "BRK.B", "BRK-B", "brk b"):
        assert spelling in reset
        assert reset.deemed_cost_usd(spelling, Decimal("5")) == \
            Decimal("5") * Decimal("30")
