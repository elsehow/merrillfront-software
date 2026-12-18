"""Tests for price fetching module."""

from datetime import date, timedelta
from decimal import Decimal
from pathlib import Path
from unittest.mock import patch

import pandas as pd
import pytest

from src.planner.prices import (
    fetch_prices,
    _Cache,
    _extract_closes,
)


@pytest.fixture(autouse=True)
def _isolate_cache(tmp_path):
    """Point the price cache at a temp file so tests don't pollute each other."""
    with patch("src.planner.prices._price_cache._path", tmp_path / ".price_cache.json"):
        yield


class TestFetchPrices:
    """Tests for fetch_prices function."""

    @patch("src.planner.prices.yf.download")
    def test_returns_decimal_prices_for_symbols(self, mock_download):
        """Should return a dict of symbol -> Decimal price."""
        # yfinance multi-symbol: MultiIndex columns like ("Close", "AAPL")
        mock_df = pd.DataFrame(
            {
                ("Close", "AAPL"): [150.25],
                ("Close", "BND"): [72.50],
            },
            index=pd.DatetimeIndex(["2024-01-02"]),
        )
        mock_df.columns = pd.MultiIndex.from_tuples(
            [("Close", "AAPL"), ("Close", "BND")]
        )
        mock_download.return_value = mock_df

        result = fetch_prices(["AAPL", "BND"])

        assert result == {
            "AAPL": Decimal("150.25"),
            "BND": Decimal("72.50"),
        }

    @patch("src.planner.prices.yf.download")
    def test_calls_yfinance_with_all_symbols(self, mock_download):
        """Should call yf.download once with all symbols batched."""
        mock_df = pd.DataFrame(
            {"Close": [100.0]},
            index=pd.to_datetime(["2026-09-04"]),
        )
        mock_download.return_value = mock_df

        fetch_prices(["VTI"])

        mock_download.assert_called_once()
        assert mock_download.call_args.kwargs["threads"] is False
        call_args = mock_download.call_args
        assert "VTI" in call_args[0][0]

    @patch("src.planner.prices.yf.download")
    def test_warns_on_missing_symbol(self, mock_download, caplog):
        """Should warn about symbols that yfinance couldn't find."""
        # yfinance multi-symbol: returns NaN for missing symbols
        import numpy as np

        mock_df = pd.DataFrame(
            {
                ("Close", "VTI"): [100.0],
                ("Close", "FAKESYMBOL"): [np.nan],
            },
            index=pd.DatetimeIndex(["2024-01-02"]),
        )
        mock_df.columns = pd.MultiIndex.from_tuples(
            [("Close", "VTI"), ("Close", "FAKESYMBOL")]
        )
        mock_download.return_value = mock_df

        result = fetch_prices(["VTI", "FAKESYMBOL"])

        assert "VTI" in result
        assert "FAKESYMBOL" not in result
        assert "FAKESYMBOL" in caplog.text

    @patch("src.planner.prices.yf.download")
    def test_empty_symbols_returns_empty(self, mock_download):
        """Should return empty dict for empty symbol list."""
        result = fetch_prices([])
        assert result == {}
        mock_download.assert_not_called()


    @patch("src.planner.prices.yf.download")
    def test_cache_hit_skips_download(self, mock_download):
        """Second call within TTL should use cache, not yfinance."""
        mock_df = pd.DataFrame(
            {"Close": [100.0]},
            index=pd.DatetimeIndex(["2024-01-02"]),
        )
        mock_download.return_value = mock_df

        # First call fetches
        result1 = fetch_prices(["VTI"])
        assert mock_download.call_count == 1

        # Second call uses cache
        result2 = fetch_prices(["VTI"])
        assert mock_download.call_count == 1  # no additional call
        assert result1 == result2

    @patch("src.planner.prices.yf.download")
    def test_cache_expires_after_ttl(self, mock_download):
        """After TTL expires, should fetch again."""
        mock_df = pd.DataFrame(
            {"Close": [100.0]},
            index=pd.DatetimeIndex(["2024-01-02"]),
        )
        mock_download.return_value = mock_df

        # First call
        fetch_prices(["VTI"])
        assert mock_download.call_count == 1

        # Simulate time passing beyond TTL
        with patch("src.planner.prices.time.time", return_value=9999999999.0):
            fetch_prices(["VTI"])
        assert mock_download.call_count == 2


# ---------------------------------------------------------------------------
# _Cache
# ---------------------------------------------------------------------------


class TestCache:
    def test_load_returns_empty_on_missing_file(self, tmp_path):
        c = _Cache(".nonexistent.json", 60)
        c._path = tmp_path / ".nonexistent.json"
        data, ts = c.load()
        assert data == {}
        assert ts == 0

    def test_save_and_load_roundtrip(self, tmp_path):
        c = _Cache(".test.json", 60)
        c._path = tmp_path / ".test.json"
        c.save({"AAPL": "150.00"})
        data, ts = c.load()
        assert data["AAPL"] == "150.00"
        assert ts > 0

    def test_is_fresh_within_ttl(self, tmp_path):
        c = _Cache(".test.json", 60)
        c._path = tmp_path / ".test.json"
        c.save({"X": "1"})
        _, ts = c.load()
        assert c.is_fresh(ts)

    def test_is_stale_beyond_ttl(self, tmp_path):
        c = _Cache(".test.json", 60)
        c._path = tmp_path / ".test.json"
        # Timestamp from far in the past
        assert not c.is_fresh(0)

    def test_load_ignores_corrupt_json(self, tmp_path):
        c = _Cache(".bad.json", 60)
        c._path = tmp_path / ".bad.json"
        c._path.write_text("{broken json!!!")
        data, ts = c.load()
        assert data == {}


# ---------------------------------------------------------------------------
# _extract_closes
# ---------------------------------------------------------------------------


class TestExtractCloses:
    def test_single_symbol(self):
        df = pd.DataFrame(
            {"Close": [150.25]},
            index=pd.DatetimeIndex(["2024-01-02"]),
        )
        result = _extract_closes(df, ["AAPL"])
        assert result == {"AAPL": 150.25}

    def test_multi_symbol(self):
        df = pd.DataFrame(
            {("Close", "AAPL"): [150.0], ("Close", "BND"): [72.5]},
            index=pd.DatetimeIndex(["2024-01-02"]),
        )
        df.columns = pd.MultiIndex.from_tuples([("Close", "AAPL"), ("Close", "BND")])
        result = _extract_closes(df, ["AAPL", "BND"])
        assert result == {"AAPL": 150.0, "BND": 72.5}

    def test_empty_dataframe(self):
        df = pd.DataFrame()
        assert _extract_closes(df, ["AAPL"]) == {}

    def test_nan_excluded(self):
        import numpy as np
        df = pd.DataFrame(
            {("Close", "AAPL"): [150.0], ("Close", "BAD"): [np.nan]},
            index=pd.DatetimeIndex(["2024-01-02"]),
        )
        df.columns = pd.MultiIndex.from_tuples([("Close", "AAPL"), ("Close", "BAD")])
        result = _extract_closes(df, ["AAPL", "BAD"])
        assert "AAPL" in result
        assert "BAD" not in result

