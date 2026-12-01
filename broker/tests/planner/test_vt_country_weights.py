"""Consistency checks for config/vt_country_weights.yaml.

These tests read the REAL config files (not tmp_path fixtures): they exist to
fail loudly when a freshly pasted VT country table no longer matches the
equity_weights / allocations blocks in config.yaml, or when a new country
shows up unclassified. See the update procedure at the top of
vt_country_weights.yaml.
"""

from decimal import Decimal
import os
from src.planner.runtime import config_dir

import pytest
import yaml

pytestmark = pytest.mark.skipif(
    os.environ.get('IBKR_PRIVATE_VALIDATION') != '1',
    reason='Requires explicitly configured private allocation evidence',
)

# Rollup drift the targets are allowed to ignore. Vanguard rounds each
# country to 0.1%, so jitter below ~0.25pp per class is table-rounding
# noise, not real drift worth churning the optimizer targets over.
ROLLUP_TOLERANCE_PP = 0.25


@pytest.fixture(scope="module")
def vt() -> dict:
    with open(config_dir() / "vt_country_weights.yaml") as f:
        return yaml.safe_load(f)


@pytest.fixture(scope="module")
def config() -> dict:
    with open(config_dir() / "config.yaml") as f:
        return yaml.safe_load(f)


def _rollup(vt: dict) -> dict[str, float]:
    """Sum country weights into allocation classes via the classification map."""
    country_class = {
        country: cls
        for cls, countries in vt["classification"].items()
        for country in countries
    }
    rollup: dict[str, float] = {}
    for country, pct in vt["weights"].items():
        rollup[country_class[country]] = rollup.get(country_class[country], 0.0) + pct
    return rollup


def test_weights_sum_to_100(vt: dict):
    total = sum(vt["weights"].values())
    assert total == pytest.approx(100.0, abs=0.5), (
        f"VT country weights sum to {total:.1f}%, expected ~100% — "
        "partial paste or Vanguard table changed shape?"
    )


def test_every_country_classified_exactly_once(vt: dict):
    classified: list[str] = [
        c for countries in vt["classification"].values() for c in countries
    ]
    dupes = {c for c in classified if classified.count(c) > 1}
    assert not dupes, f"countries in more than one class: {dupes}"

    unclassified = set(vt["weights"]) - set(classified)
    assert not unclassified, (
        f"countries in the weights table with no classification: {unclassified} — "
        "add them to `classification:` under their FTSE bucket"
    )


def test_classes_match_allocation_classes(vt: dict, config: dict):
    assert set(vt["classification"]) == set(config["equity_weights"])


def test_equity_weights_match_rollup(vt: dict, config: dict):
    """config.yaml's equity_weights must be the rollup of the country table."""
    rollup = _rollup(vt)
    for cls, target in config["equity_weights"].items():
        got_pp = rollup.get(cls, 0.0)
        want_pp = float(target) * 100
        assert got_pp == pytest.approx(want_pp, abs=ROLLUP_TOLERANCE_PP), (
            f"equity_weights.{cls} = {want_pp:.1f}% but the VT table "
            f"(as_of {vt['as_of']}) rolls up to {got_pp:.1f}% — "
            "update equity_weights AND the allocations blocks in config.yaml"
        )


def test_allocation_blocks_derive_from_equity_weights(config: dict):
    """Every allocations block must be (1 - bonds) x equity_weights per class."""
    equity_weights = {k: Decimal(str(v)) for k, v in config["equity_weights"].items()}
    for name, block in config["allocations"].items():
        if name == "merrillfront":
            assert block == {}, "The live Plan allocation must not have saved numeric weights"
            continue
        block = {k: Decimal(str(v)) for k, v in block.items()}
        assert sum(block.values()) == 1, f"allocations.{name} does not sum to 1"
        equity_fraction = 1 - block.pop("Bonds")
        for cls, weight in block.items():
            expected = equity_fraction * equity_weights[cls]
            assert abs(weight - expected) <= Decimal("0.00015"), (
                f"allocations.{name}.{cls} = {weight} but "
                f"{equity_fraction} equity x {equity_weights[cls]} = {expected:.5f}"
            )
