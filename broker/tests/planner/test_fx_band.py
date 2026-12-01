"""USD/CAD rates outside (0.9, 1.8) are refused, from the cache or the wire.

The 2026-08 incident: .fx_cache.json held 0.006 for 971 dates and every CAD
figure (ACB, the loss-bank headroom, the CA tax leg) was silently wrong by
two orders of magnitude. fetch_fx_rates degrades on fetch errors by design;
an out-of-band rate is not a fetch error and must not degrade.
"""

from datetime import date
from decimal import Decimal

import pytest

from src.planner import prices
from src.planner.prices import FxRateOutOfBand, fetch_fx_rates


class _StubCache:
    def __init__(self, hits):
        self.hits = hits

    def check(self, keys):
        return dict(self.hits), [k for k in keys if k not in self.hits], {}

    def update(self, cache_data, new):
        pass


def test_corrupt_cache_hit_is_refused(monkeypatch):
    monkeypatch.setattr(prices, "_fx_cache", _StubCache({"2026-08-04": "0.006"}))
    with pytest.raises(FxRateOutOfBand, match=r"0\.006 on 2026-08-04 from \.fx_cache\.json"):
        fetch_fx_rates([date(2026, 8, 4)])


def test_sane_cache_hits_pass(monkeypatch):
    monkeypatch.setattr(prices, "_fx_cache", _StubCache({"2026-08-04": "1.4061"}))
    assert fetch_fx_rates([date(2026, 8, 4)]) == {date(2026, 8, 4): Decimal("1.4061")}


def test_inverted_wire_quote_is_refused(monkeypatch):
    """yfinance handing back USD-per-CAD where CAD-per-USD is expected
    inverts to ~2.0: outside the band, so refused rather than cached."""
    import pandas as pd
    monkeypatch.setattr(prices, "_fx_cache", _StubCache({}))
    df = pd.DataFrame({"Close": [0.5]}, index=[pd.Timestamp("2026-08-04")])
    monkeypatch.setattr(prices.yf, "download", lambda *a, **k: df)
    with pytest.raises(FxRateOutOfBand, match="yfinance"):
        fetch_fx_rates([date(2026, 8, 4)])
