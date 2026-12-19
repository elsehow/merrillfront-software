"""Shared opening basis loading. Invented inputs only, no network."""

from datetime import date
from decimal import Decimal

from src.planner.types import TaxLot


def _lot(symbol, quantity, price, open_date=date(2021, 1, 4)):
    return TaxLot(
        symbol=symbol, quantity=Decimal(quantity),
        cost_basis=Decimal("1"), open_date=open_date,
        market_price=Decimal(price), holding_period_date=open_date,
    )


def test_shared_basis_preserves_invented_opening_basis_ranges(tmp_path):
    import hashlib
    import json
    from types import SimpleNamespace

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
    # One pool of three shares: CAD 240, 300 and 360, so 80, 100 and 120 a share.
    assert basis.lot_costs == (
        ("EXAMPLE", Decimal("80"), Decimal("100"), Decimal("120")),
        ("EXAMPLE", Decimal("160"), Decimal("200"), Decimal("240")),
    )


def test_native_pool_groups_share_classes_and_renamed_companies():
    from src.planner.merrillfront_tax import canadian_opening_basis, canadian_pools

    assert canadian_pools(["BRK B", "BRK.B", "FB", "EXAMPLE"]) == {
        "BRK B": "BRK-B", "BRK.B": "BRK-B", "FB": "META", "EXAMPLE": "EXAMPLE",
    }
    assert canadian_pools([]) == {}
    rate = dict(low=Decimal("1.3"), value=Decimal("1.3"), high=Decimal("1.3"))
    costs = canadian_opening_basis([
        dict(symbol="BRK B", shares=Decimal("10"), opening_value=Decimal("1000"), cad_per_usd=rate),
        dict(symbol="BRK.B", shares=Decimal("30"), opening_value=Decimal("2000"), cad_per_usd=rate),
    ])
    # 40 shares cost CAD 3,900 together: 97.50 a share whichever lot is sold.
    assert costs == (
        ("BRK-B", Decimal("975"), Decimal("975"), Decimal("975")),
        ("BRK-B", Decimal("2925"), Decimal("2925"), Decimal("2925")),
    )


def test_native_pool_refuses_a_cost_range_out_of_order():
    import pytest

    from src.planner.merrillfront_tax import TaxEngineUnavailable, canadian_opening_basis

    with pytest.raises(TaxEngineUnavailable):
        canadian_opening_basis([dict(
            symbol="EXAMPLE", shares=Decimal("1"), opening_value=Decimal("100"),
            cad_per_usd=dict(low=Decimal("2"), value=Decimal("1"), high=Decimal("3")))])


def test_native_pool_refuses_a_blank_symbol():
    import pytest

    from src.planner.merrillfront_tax import TaxEngineUnavailable, canadian_pools

    with pytest.raises(TaxEngineUnavailable):
        canadian_pools(["EXAMPLE", " "])


def test_gain_estimates_take_reference_then_high_then_low_cost():
    from types import SimpleNamespace

    from src.planner.optimizer.joint_tax import native_costs

    shared = SimpleNamespace(lot_costs=(
        ("EXAMPLE", Decimal("80"), Decimal("100"), Decimal("120")),
        ("OTHER", Decimal("1"), Decimal("2"), Decimal("3")),
    ))
    assert native_costs(shared) == {
        0: (Decimal("100"), Decimal("120"), Decimal("80")),
        1: (Decimal("2"), Decimal("3"), Decimal("1")),
    }


def test_shared_basis_refuses_a_lot_without_shares(tmp_path):
    import hashlib
    import json
    from types import SimpleNamespace

    import pytest

    from src.planner.facts import FactsUnavailable
    from src.planner.shared_basis import load_shared_basis

    positions = tmp_path / "lots.csv"
    positions.write_text("Symbol,AssetClass,PositionValue,Quantity\nEXAMPLE,STK,100,0\n")
    ratios = {"low": "1", "value": "1", "high": "1", "provenance": "invented range"}
    (tmp_path / "basis.yaml").write_text(json.dumps({
        "as_of": "2026-03-01", "provenance": "invented opening marks",
        "lots_sha256": hashlib.sha256(positions.read_bytes()).hexdigest(),
        "lots": [{"row": 0, "symbol": "EXAMPLE", "cad_per_usd": ratios}],
    }))
    plan = tmp_path / "plan.yaml"
    plan.write_text(json.dumps({
        "evaluation_date": "2026-03-01",
        "accounts": [{"name": "example", "opening_basis_file": "basis.yaml"}],
        "opening_tax_year": {"as_of": "2026-03-01", "income": []},
    }))
    facts = SimpleNamespace(plan_path=plan, account="example", owner="example-owner")
    with pytest.raises(FactsUnavailable):
        load_shared_basis(facts, positions, [_lot("EXAMPLE", "0", "150")])


def test_native_costs_match_an_independent_average_on_invented_lots():
    from decimal import localcontext
    from random import Random

    from src.planner.merrillfront_tax import canadian_opening_basis

    rng = Random(47)
    # Three spellings of one share class, an earlier and a current ticker, and unrelated symbols.
    symbols = ["OAK A", "OAK.A", "OAK-A", "FB", "META", "CEDAR", "MAPLE", "ELM", "BIRCH"]
    pool_of = {"OAK A": "OAK-A", "OAK.A": "OAK-A", "FB": "META"}
    lots = []
    for _ in range(240):
        low = Decimal(rng.randrange(900_000, 1_300_000)) / 10 ** 6
        mid = low + Decimal(rng.randrange(0, 200_000)) / 10 ** 6
        lots.append(dict(
            symbol=rng.choice(symbols),
            shares=Decimal(rng.randrange(1, 10 ** 6)) / 10 ** rng.choice([0, 0, 3, 6]),
            opening_value=Decimal(rng.randrange(1, 10 ** 10)) / 100,
            cad_per_usd=dict(low=low, value=mid, high=mid + Decimal(rng.randrange(0, 200_000)) / 10 ** 6)))
    costs = canadian_opening_basis(lots)
    assert len({lot["symbol"] for lot in lots}) == len(symbols)
    # The proved books keep each lot's cost in whole cents, so a lot's share of its pool differs
    # from the exact average by at most half a cent for each lot of the pool, and one cent more.
    cent = Decimal("0.01")
    with localcontext() as exact:
        exact.prec = 80
        for column, estimate in enumerate(("low", "value", "high"), start=1):
            shares, cost, count = {}, {}, {}
            for lot in lots:
                pool = pool_of.get(lot["symbol"], lot["symbol"])
                shares[pool] = shares.get(pool, 0) + lot["shares"]
                cost[pool] = cost.get(pool, 0) + lot["opening_value"] * lot["cad_per_usd"][estimate]
                count[pool] = count.get(pool, 0) + 1
            assigned = dict.fromkeys(cost, Decimal(0))
            for lot, row in zip(lots, costs, strict=True):
                pool = pool_of.get(lot["symbol"], lot["symbol"])
                assert row[0] == pool
                expected = lot["shares"] * cost[pool] / shares[pool]
                assert abs(row[column] - expected) <= cent * (Decimal(count[pool]) / 2 + 1)
                assert row[column] == row[column].quantize(cent)
                assigned[pool] += row[column]
            # The lots of a pool carry its whole cost, to the cent for each lot.
            assert all(abs(assigned[pool] - cost[pool]) <= cent * (count[pool] + 1) for pool in cost)
