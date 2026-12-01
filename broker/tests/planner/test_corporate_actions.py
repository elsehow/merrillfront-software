"""Corporate actions & pre-residency removals in the exact ACB replay.

Synthetic fixtures throughout: injected FX, no network.
"""

from datetime import date
from decimal import Decimal

import pytest

from src.planner.acb_reset import AcbReset, ResetPosition
from src.planner.canadian_tax import build_acb_pools_exact
from src.planner.corporate_actions import (
    CorporateAction,
    load_corporate_actions,
)
from src.planner.trade_history import HistoricalSale
from src.planner.types import TaxLot

AS_OF = date(2022, 1, 15)
FX = {
    AS_OF: Decimal("1.25"),
    date(2022, 4, 1): Decimal("1.25"),
    date(2023, 6, 1): Decimal("1.20"),
    date(2024, 6, 3): Decimal("1.40"),
}

RESET = AcbReset(
    as_of=AS_OF,
    positions={
        "OLD": ResetPosition(shares=Decimal("4"), fmv_usd=Decimal("100")),
        "NEW": ResetPosition(shares=Decimal("10"), fmv_usd=Decimal("50")),
        "PARENT": ResetPosition(shares=Decimal("20"), fmv_usd=Decimal("30")),
    },
)


def _sale(symbol, sale_date, qty, proceeds, cost, open_date,
          account="wf-example"):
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


def _conv(**kw):
    kw.setdefault("date", date(2023, 1, 2))
    kw.setdefault("kind", "conversion")
    kw.setdefault("source", "OLD")
    kw.setdefault("target", "NEW")
    kw.setdefault("target_shares", Decimal("8"))
    kw.setdefault("basis_fraction", None)
    kw.setdefault("pot_shares", Decimal("0"))
    kw.setdefault("reclaim_shares", Decimal("0"))
    return CorporateAction(**kw)


def test_conversion_rolls_all_cost_and_zeroes_source():
    r = build_acb_pools_exact(RESET, [], [], FX, corporate_actions=[_conv()])
    assert r.pools["OLD"].total_shares == 0
    assert r.pools["OLD"].total_cad_cost == 0
    assert r.pools["NEW"].total_shares == Decimal("18")
    # NEW pool cost = its own seed + OLD's entire deemed cost, no gain.
    expected = (Decimal("10") * Decimal("50") + Decimal("4") * Decimal("100")
                ) * Decimal("1.25")
    assert r.pools["NEW"].total_cad_cost == expected
    assert r.yearly == {}


def test_spinoff_moves_basis_fraction():
    act = _conv(kind="spinoff", source="PARENT", target="CHILD",
                target_shares=Decimal("2"), basis_fraction=Decimal("0.1"),
                date=date(2022, 4, 1))
    r = build_acb_pools_exact(RESET, [], [], FX, corporate_actions=[act])
    parent_cost = Decimal("20") * Decimal("30") * Decimal("1.25")
    assert r.pools["PARENT"].total_shares == Decimal("20")
    assert r.pools["PARENT"].total_cad_cost == parent_cost * Decimal("0.9")
    assert r.pools["CHILD"].total_shares == Decimal("2")
    assert r.pools["CHILD"].total_cad_cost == parent_cost * Decimal("0.1")
    assert r.yearly == {}


def test_spinoff_child_sale_with_inherited_preresset_date_not_unseeded():
    """A spinoff child's 1099 leg carries the parent lot's pre-reset open
    date; with the action configured it is neither unseeded nor a
    phantom buy — the event supplies the shares (the EMBC case)."""
    act = _conv(kind="spinoff", source="PARENT", target="CHILD",
                target_shares=Decimal("2"), basis_fraction=Decimal("0.1"),
                date=date(2022, 4, 1))
    s = _sale("CHILD", date(2022, 4, 1), "2", "60", "58",
              open_date=date(2021, 7, 26))
    r = build_acb_pools_exact(RESET, [s], [], FX, corporate_actions=[act])
    assert not r.unseeded
    assert not r.incidents
    assert r.pools["CHILD"].total_shares == 0
    child_cost = Decimal("20") * Decimal("30") * Decimal("1.25") * Decimal("0.1")
    expected = Decimal("60") * Decimal("1.25") - child_cost
    assert r.net_for_year(2022) == expected


def test_pot_shares_cover_various_rows_instead_of_synthesis():
    """Spinoff shares later sold under an aggregated row draw the pot at
    rolled-over basis, not a synthesized US-cost buy (the WBD case)."""
    act = _conv(kind="spinoff", source="PARENT", target="CHILD",
                target_shares=Decimal("2"), basis_fraction=Decimal("0.1"),
                pot_shares=Decimal("2"), date=date(2022, 4, 1))
    s = _sale("CHILD", date(2023, 6, 1), "2", "70", "999", open_date=None)
    r = build_acb_pools_exact(RESET, [s], [], FX, corporate_actions=[act])
    child_cost = Decimal("20") * Decimal("30") * Decimal("1.25") * Decimal("0.1")
    expected = Decimal("70") * Decimal("1.20") - child_cost
    assert r.net_for_year(2023) == expected
    assert r.pools["CHILD"].total_shares == 0
    assert not r.incidents


def test_actions_supplied_out_of_date_order_open_their_pots_on_their_own_dates():
    """Basis rolled into spinoff shares must not be replaced by a
    synthesized purchase because a later action was listed first."""
    spinoff = _conv(kind="spinoff", source="PARENT", target="CHILD",
                    target_shares=Decimal("2"), basis_fraction=Decimal("0.1"),
                    pot_shares=Decimal("2"), date=date(2022, 4, 1))
    later = _conv(date=date(2024, 6, 3))
    sale = _sale("CHILD", date(2023, 6, 1), "2", "70", "999", open_date=None)
    in_order = build_acb_pools_exact(RESET, [sale], [], FX, corporate_actions=[spinoff, later])
    listed_late_first = build_acb_pools_exact(RESET, [sale], [], FX, corporate_actions=[later, spinoff])
    child_cost = Decimal("20") * Decimal("30") * Decimal("1.25") * Decimal("0.1")
    assert in_order.net_for_year(2023) == Decimal("70") * Decimal("1.20") - child_cost
    assert listed_late_first.net_for_year(2023) == in_order.net_for_year(2023)
    assert not listed_late_first.incidents


def test_reclaim_releases_seed_reservation():
    """Conversion shares surviving as pre-reset-dated lots pin the
    target's seed; reclaim releases it so a Various row can draw seed
    instead of synthesizing (the XOM/CVX case)."""
    act = _conv(target_shares=Decimal("8"), reclaim_shares=Decimal("8"),
                date=date(2023, 1, 2))
    # The surviving conversion lot: NEW symbol, pre-reset date -> would
    # reserve 8 of NEW's 10-share seed without the reclaim.
    lots = [_lot("NEW", "8", "400", date(2021, 5, 1))]
    # Aggregated row selling 10 sh: with the reclaim the full seed is
    # free, so nothing is synthesized and basis is the blended pool.
    s = _sale("NEW", date(2024, 6, 3), "10", "800", "999", open_date=None)
    r = build_acb_pools_exact(RESET, [s], lots, FX, corporate_actions=[act])
    assert not r.incidents
    # Pool: seed 10 + conversion 8, sold 10 -> 8 remain (the lot).
    assert r.pools["NEW"].total_shares == Decimal("8")
    pool_cost = (Decimal("10") * Decimal("50")
                 + Decimal("4") * Decimal("100")) * Decimal("1.25")
    avg = pool_cost / Decimal("18")
    expected = Decimal("800") * Decimal("1.40") - Decimal("10") * avg
    assert r.net_for_year(2024) == expected


def test_preresidency_window_sale_removed_without_gain():
    """A sale executed in the T+2 window before the reset settled after
    the snapshot: its shares leave the seed at average cost, no CA gain
    in this invented settlement-date example."""
    s = _sale("OLD", AS_OF, "3", "310", "290", open_date=date(2022, 1, 1))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert r.yearly == {}
    assert r.pools["OLD"].total_shares == Decimal("1")
    expected_cost = Decimal("1") * Decimal("100") * Decimal("1.25")
    assert r.pools["OLD"].total_cad_cost == expected_cost
    assert r.removals == (("OLD", Decimal("3")),)


def test_preresidency_window_sale_not_removed_for_betterment():
    """Betterment's snapshot is trade-dated: its reset-day sale is
    already absent from the seed, so no removal in this invented trade-date example."""
    s = _sale("OLD", AS_OF, "3", "310", "290", open_date=date(2022, 1, 1),
              account="betterment-example")
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert r.pools["OLD"].total_shares == Decimal("4")
    assert r.removals == ()


def test_open_after_sale_clamped():
    """A broker row with acquired-after-sold dates (Betterment day/month
    transposition) is treated as bought at the sale date, not an
    incident."""
    s = _sale("SOLO", date(2023, 6, 1), "2", "100", "90",
              open_date=date(2024, 6, 3))
    r = build_acb_pools_exact(RESET, [s], [], FX)
    assert not r.incidents
    expected = (Decimal("100") - Decimal("90")) * Decimal("1.20")
    assert r.net_for_year(2023) == expected


def test_loader_roundtrip(tmp_path):
    p = tmp_path / "corporate_actions.yaml"
    p.write_text(
        "actions:\n"
        "  - date: 2024-05-03\n"
        "    kind: conversion\n"
        "    source: \"PXD\"\n"
        "    target: \"XOM\"\n"
        "    target_shares: 9.2936\n"
        "    reclaim_shares: 9.2936\n"
        "  - date: 2022-04-01\n"
        "    kind: spinoff\n"
        "    source: \"BDX\"\n"
        "    target: \"EMBC\"\n"
        "    target_shares: 0.2\n"
        "    basis_fraction: 0.02294\n"
    )
    acts = load_corporate_actions(p)
    assert [a.date for a in acts] == [date(2022, 4, 1), date(2024, 5, 3)]
    assert acts[0].kind == "spinoff"
    assert acts[0].basis_fraction == Decimal("0.02294")
    assert acts[1].target_shares == Decimal("9.2936")
    assert acts[1].pot_shares == 0


def test_loader_absent_file(tmp_path):
    assert load_corporate_actions(tmp_path / "nope.yaml") == ()


def test_loader_rejects_fraction_on_conversion(tmp_path):
    p = tmp_path / "bad.yaml"
    p.write_text(
        "actions:\n"
        "  - date: 2024-05-03\n"
        "    kind: conversion\n"
        "    source: \"A\"\n"
        "    target: \"B\"\n"
        "    target_shares: 1\n"
        "    basis_fraction: 0.5\n"
    )
    with pytest.raises(ValueError, match="basis_fraction"):
        load_corporate_actions(p)


def test_loader_rejects_unquoted_boolean_ticker(tmp_path):
    p = tmp_path / "bad.yaml"
    p.write_text(
        "actions:\n"
        "  - date: 2024-05-03\n"
        "    kind: conversion\n"
        "    source: ON\n"
        "    target: \"B\"\n"
        "    target_shares: 1\n"
    )
    with pytest.raises(ValueError, match="quote"):
        load_corporate_actions(p)
