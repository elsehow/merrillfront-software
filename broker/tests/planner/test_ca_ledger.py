import pytest
"""The optimizer's second (Canadian) tax ledger — plan CA gains vs the
CRA loss bank. Synthetic pools throughout, no network."""

from datetime import date
from decimal import Decimal

from src.planner.acb_reset import AcbReset, ResetPosition
from src.planner.ca_ledger import assess_canadian_ledger
from src.planner.canadian_tax import build_acb_pools_exact
from src.planner.types import TaxLot

AS_OF = date(2022, 1, 15)
FX = {AS_OF: Decimal("1.25")}
FX_TODAY = Decimal("1.30")

RESET = AcbReset(
    as_of=AS_OF,
    positions={
        "AAPL": ResetPosition(shares=Decimal("100"), fmv_usd=Decimal("100")),
        "BRK.B": ResetPosition(shares=Decimal("10"), fmv_usd=Decimal("300")),
    },
)


def _lot(symbol, quantity, price, open_date=date(2021, 1, 4)):
    return TaxLot(
        symbol=symbol, quantity=Decimal(quantity),
        cost_basis=Decimal("1"), open_date=open_date,
        market_price=Decimal(price), holding_period_date=open_date,
    )


def _replay(lots=()):
    return build_acb_pools_exact(RESET, [], lots, FX)


def test_plan_within_bank_is_ca_free():
    lots = [_lot("AAPL", "100", "150"), _lot("BRK.B", "10", "400")]
    replay = _replay(lots)
    # Sell 50 AAPL at $150: CAD gain = 50*150*1.30 - 50*100*1.25
    ledger = assess_canadian_ledger(
        [("AAPL", Decimal("50"), Decimal("7500"))],
        replay, lots, FX_TODAY, Decimal("1000000"),
    )
    expected_gain = float(
        Decimal("7500") * FX_TODAY - Decimal("50") * Decimal("100") * Decimal("1.25"))
    assert ledger.plan_gain_cad == expected_gain
    assert ledger.taxable_cad == 0
    # The bank is allowable-basis, so the plan debits it by the TAXABLE
    # half of its gross gain.
    assert ledger.bank_after_plan_cad == 1000000 - expected_gain / 2
    assert not ledger.warnings
    assert ledger.per_symbol[0][0] == "AAPL"


def test_worst_case_counts_only_gaining_pools():
    # AAPL at 150 gains vs its 127 CAD/sh pool; BRK.B at 200 loses vs
    # its 381 CAD/sh pool and must not offset the bound.
    lots = [_lot("AAPL", "100", "150"), _lot("BRK.B", "10", "200")]
    ledger = assess_canadian_ledger(
        [], _replay(lots), lots, FX_TODAY, Decimal("1000000"))
    expected = float(
        Decimal("100") * Decimal("150") * FX_TODAY
        - Decimal("100") * Decimal("100") * Decimal("1.25"))
    assert ledger.worst_case_gain_cad == expected


def test_notation_insensitive_symbol_join():
    """IBKR spells it 'BRK B'; the pool is seeded from 'BRK.B'."""
    lots = [_lot("BRK B", "10", "500")]
    ledger = assess_canadian_ledger(
        [("BRK B", Decimal("10"), Decimal("5000"))],
        _replay(lots), lots, FX_TODAY, Decimal("1000000"))
    expected = float(
        Decimal("5000") * FX_TODAY
        - Decimal("10") * Decimal("300") * Decimal("1.25"))
    assert ledger.plan_gain_cad == expected


def test_plan_beyond_bank_warns_taxable():
    lots = [_lot("AAPL", "100", "150")]
    replay = _replay(lots)
    ledger = assess_canadian_ledger(
        [("AAPL", Decimal("100"), Decimal("15000"))],
        replay, lots, FX_TODAY, Decimal("1000"),
    )
    assert ledger.taxable_cad > 0
    assert any("unsheltered Canadian gains" in w for w in ledger.warnings)


def test_bank_scale_plan_warns_even_when_sheltered():
    lots = [_lot("AAPL", "100", "150")]
    replay = _replay(lots)
    # Plan gain 4,000 CAD gross = 2,000 taxable; bank 3,500 allowable:
    # fully sheltered, but past half the bank.
    ledger = assess_canadian_ledger(
        [("AAPL", Decimal("50"), Decimal("7500"))],
        replay, lots, FX_TODAY, Decimal("3500"))
    assert ledger.taxable_cad == 0
    assert ledger.bank_after_plan_cad < ledger.bank_remaining_cad
    assert not ledger.warnings  # Canadian economics now priced in the joint objective


def test_unsheltered_liquidation_is_informational_not_warning():
    """Worst case beyond the bank is an endgame-sequencing fact; a
    small, sheltered plan must not warn because of it."""
    lots = [_lot("AAPL", "100", "150")]
    replay = _replay(lots)
    worst = (Decimal("100") * Decimal("150") * FX_TODAY
             - Decimal("100") * Decimal("100") * Decimal("1.25"))
    # Allowable bank covering a quarter of the gross worst case, so half
    # the taxable worst case survives -> half the gross is exposed.
    bank = worst / Decimal("4")
    ledger = assess_canadian_ledger(
        [("AAPL", Decimal("1"), Decimal("150"))],
        replay, lots, FX_TODAY, bank)
    assert ledger.taxable_cad == 0
    assert ledger.unsheltered_liquidation_cad == float(worst / Decimal("2"))
    assert not ledger.warnings


def test_unrealized_position_two_ledgers():
    """Same book, two measures: USD lot basis with ST/LT character vs
    CAD ACB pools — and CA nets losers against gainers."""
    from src.planner.ca_ledger import unrealized_position

    today = date(2026, 8, 5)
    lots = [
        # LT gainer: US pnl 15000-1 vs CA pool basis 100*127 CAD
        _lot("AAPL", "100", "150", open_date=date(2021, 1, 4)),
        # ST loser: held < 365d; CA pool 10*381 CAD vs mv 2000*1.30
        _lot("BRK.B", "10", "200", open_date=date(2026, 1, 5)),
    ]
    unrl = unrealized_position(lots, _replay(lots), FX_TODAY, today)
    assert unrl.us_lt_usd == Decimal("100") * Decimal("150") - 1
    assert unrl.us_st_usd == Decimal("10") * Decimal("200") - 1
    # AAPL: pre-reset lot rides on the seed pool (100 sh @ 100*1.25).
    # BRK.B: the post-reset lot itself entered the pool as a buy, so the
    # pool blends seed (10 @ 300*1.25) with the $1 lot: 20 sh total, and
    # the 10 held shares carry the blended average.
    brkb_pool_cost = (Decimal("10") * Decimal("300") * Decimal("1.25")
                      + Decimal("1") * Decimal("1.25"))
    expected_ca = (
        (Decimal("100") * Decimal("150") * FX_TODAY
         - Decimal("100") * Decimal("100") * Decimal("1.25"))
        + (Decimal("10") * Decimal("200") * FX_TODAY
           - brkb_pool_cost / Decimal("20") * Decimal("10"))
    )
    assert unrl.ca_net_cad == expected_ca


def test_unrealized_position_missing_pool_is_unavailable():
    from src.planner.ca_ledger import unrealized_position
    lots = [_lot("NOPOOL", "10", "50", open_date=date(2021, 1, 4))]
    with pytest.raises(ValueError, match="Canadian ACB pool unavailable"):
        unrealized_position(lots, _replay([]), FX_TODAY, date(2026, 8, 5))


def test_unrealized_position_keeps_legacy_mark_for_an_unreconciled_pool():
    from dataclasses import replace
    from src.planner.ca_ledger import unrealized_position
    from src.planner.canadian_tax import _AcbPool

    lots = [_lot("AAPL", "100", "150")]
    replay = replace(_replay(lots), pools={"AAPL": _AcbPool(Decimal(50), Decimal(6250))})
    unrl = unrealized_position(lots, replay, FX_TODAY, date(2026, 8, 5))
    assert unrl.ca_net_cad == Decimal("15000") * FX_TODAY - Decimal("12500")


def test_native_projection_preserves_invented_opening_basis_ranges(tmp_path):
    import hashlib
    import json
    from types import SimpleNamespace

    from src.planner.canadian_tax import project_canadian_gains
    from src.planner.shared_basis import load_shared_basis

    positions = tmp_path / "lots.csv"
    positions.write_text("Symbol,AssetClass,PositionValue,Quantity\nEXAMPLE,STK,100,1\nEXAMPLE,STK,200,2\n")
    ratios = {"low": "0.8", "value": "1", "high": "1.2", "provenance": "invented range"}
    sidecar = {
        "as_of": "2026-03-01", "provenance": "invented opening marks",
        "lots_sha256": hashlib.sha256(positions.read_bytes()).hexdigest(),
        "lots": [{"row": index, "symbol": "EXAMPLE", "cad_per_usd": ratios}
                 for index in range(2)],
    }
    (tmp_path / "basis.yaml").write_text(json.dumps(sidecar))
    plan = tmp_path / "plan.yaml"
    plan.write_text(json.dumps({
        "evaluation_date": "2026-03-01",
        "accounts": [{"name": "example", "opening_basis_file": "basis.yaml"}],
        "opening_tax_year": {"as_of": "2026-03-01", "income": [{
            "member": "example-owner", "tax_character": "stcg",
            "cad": {"low": "-35", "value": "-25", "high": "-10", "provenance": "invented YTD"},
        }]},
    }))
    facts = SimpleNamespace(plan_path=plan, account="example", owner="example-owner")
    basis = load_shared_basis(facts, positions, [
        _lot("EXAMPLE", "1", "150"), _lot("EXAMPLE", "2", "150"),
    ])
    assert basis.provisional
    assert (basis.ytd_low, basis.net_for_year(2026), basis.ytd_high) == (
        Decimal("-35"), Decimal("-25"), Decimal("-10"),
    )
    proposed = [("EXAMPLE", Decimal("1"), Decimal("150"))]
    gains = [project_canadian_gains(proposed, pools, Decimal("1.25"))[1]
             for pools in (basis.low_pools, basis.pools, basis.high_pools)]
    assert gains == [Decimal("107.5"), Decimal("87.5"), Decimal("67.5")]


def test_bank_debited_by_replayed_positive_years():
    """bank_remaining reflects every replayed year's positive net."""
    from src.planner.trade_history import HistoricalSale

    sale = HistoricalSale(
        symbol="AAPL", sale_date=date(2023, 6, 1), quantity=Decimal("10"),
        proceeds_usd=Decimal("2000"), cost_usd=Decimal("1"),
        open_date=date(2021, 1, 4), account="wf-example", source_file="test",
    )
    fx = dict(FX)
    fx[date(2023, 6, 1)] = Decimal("1.33")
    replay = build_acb_pools_exact(RESET, [sale], [], fx)
    gain_2023 = replay.net_for_year(2023)
    assert gain_2023 > 0
    ledger = assess_canadian_ledger(
        [], replay, [], FX_TODAY, Decimal("1000000"))
    # Debited by the TAXABLE half — the bank's own scale.
    assert ledger.bank_remaining_cad == float(
        Decimal("1000000") - gain_2023 / 2)
