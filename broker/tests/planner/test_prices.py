"""Tests for price fetching module."""

from datetime import date, timedelta
from decimal import Decimal
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch, MagicMock

import pandas as pd
import pytest

from src.planner.prices import (
    fetch_historical_values,
    fetch_prices,
    fetch_split_events,
    fetch_split_factors,
    refresh_portfolio_prices,
    _Cache,
    _extract_closes,
)
from src.planner import clock, prices
from src.planner.types import Cash, Portfolio, TaxLot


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


class TestRefreshPortfolioPrices:
    """Tests for refresh_portfolio_prices function."""

    def _make_lot(self, symbol: str, market_price: Decimal) -> TaxLot:
        """Helper to create a TaxLot with a specific market price."""
        return TaxLot(
            symbol=symbol,
            quantity=Decimal("10"),
            cost_basis=Decimal("1000"),
            open_date=date.today() - timedelta(days=400),
            market_price=market_price,
            holding_period_date=date.today() - timedelta(days=400),
        )

    def _make_portfolio(self, lots: list[TaxLot]) -> Portfolio:
        return Portfolio(
            lots=tuple(lots),
            cash=Cash(currency="USD", amount=Decimal("5000")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )

    @patch("src.planner.prices.fetch_prices")
    def test_updates_lot_market_prices(self, mock_fetch):
        """Should replace market_price on each lot with fresh price."""
        lot = self._make_lot("AAPL", Decimal("100"))
        portfolio = self._make_portfolio([lot])
        mock_fetch.return_value = {"AAPL": Decimal("155.50")}
        refreshed = refresh_portfolio_prices(portfolio)
        assert refreshed.lots[0].market_price == Decimal("155.50")
        assert refreshed.lots[0].symbol == "AAPL"

    @patch("src.planner.prices.fetch_prices")
    def test_preserves_other_lot_fields(self, mock_fetch):
        """Should not change cost_basis, quantity, dates etc."""
        lot = self._make_lot("AAPL", Decimal("100"))
        portfolio = self._make_portfolio([lot])
        mock_fetch.return_value = {"AAPL": Decimal("155.50")}
        refreshed = refresh_portfolio_prices(portfolio)
        assert refreshed.lots[0].quantity == lot.quantity
        assert refreshed.lots[0].cost_basis == lot.cost_basis
        assert refreshed.lots[0].open_date == lot.open_date

    @patch("src.planner.prices.fetch_prices")
    def test_preserves_cash_and_metadata(self, mock_fetch):
        """Should not change cash, realized_trades, or export_date."""
        lot = self._make_lot("VTI", Decimal("200"))
        portfolio = self._make_portfolio([lot])
        mock_fetch.return_value = {"VTI": Decimal("210")}
        refreshed = refresh_portfolio_prices(portfolio)
        assert refreshed.cash == portfolio.cash
        assert refreshed.realized_trades == portfolio.realized_trades
        assert refreshed.export_date == portfolio.export_date

    @patch("src.planner.prices.fetch_prices")
    def test_deduplicates_symbols_for_fetch(self, mock_fetch):
        """Should only fetch each symbol once even if multiple lots exist."""
        lot1 = self._make_lot("AAPL", Decimal("100"))
        lot2 = self._make_lot("AAPL", Decimal("100"))
        portfolio = self._make_portfolio([lot1, lot2])
        mock_fetch.return_value = {"AAPL": Decimal("155")}
        refresh_portfolio_prices(portfolio)
        symbols_arg = mock_fetch.call_args[0][0]
        assert len(symbols_arg) == 1

    @patch("src.planner.prices.fetch_prices")
    def test_keeps_csv_price_if_fetch_misses_symbol(self, mock_fetch):
        """If yfinance can't find a symbol, keep the CSV price."""
        lot = self._make_lot("OBSCURE", Decimal("50"))
        portfolio = self._make_portfolio([lot])
        mock_fetch.return_value = {}
        refreshed = refresh_portfolio_prices(portfolio)
        assert refreshed.lots[0].market_price == Decimal("50")

    def test_rejects_future_dated_provider_mark(self, monkeypatch):
        from src.planner.prices import _price_cache

        lot = self._make_lot('VTI', Decimal('100'))
        book = self._make_portfolio([lot])

        def fetch(symbols, **kwargs):
            assert symbols == ['VTI']
            tomorrow = (date.today() + timedelta(days=1)).isoformat()
            _price_cache.update({}, {'VTI': ['110', tomorrow]})
            return {'VTI': Decimal(110)}

        monkeypatch.setattr('src.planner.prices.fetch_prices', fetch)
        refreshed = refresh_portfolio_prices(book)
        assert refreshed.lots == (lot,)
        assert refreshed.price_as_of is None
        assert any('Quote date unavailable for VTI' in warning for warning in refreshed.data_warnings)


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


def test_startup_does_not_apply_quotes_older_than_export(monkeypatch):
    from src.planner.prices import _price_cache
    _price_cache.save({'VTI':['50','2026-09-04']})
    book = Portfolio(
        lots=(TaxLot(symbol='VTI',quantity=Decimal(10),cost_basis=Decimal(900),market_price=Decimal(100),open_date=date(2025,1,1),holding_period_date=date(2025,1,1)),),
        cash=Cash(currency="USD",amount=Decimal(2000)),realized_trades=(),dividends=(),export_date=date(2026,10,2))
    def fetch(symbols, **kwargs):
        assert 'VTI' not in _price_cache.load()[0]
        _price_cache.update({}, {'VTI':['110',date.today().isoformat()]})
        return {'VTI':Decimal(110)}
    monkeypatch.setattr('src.planner.prices.fetch_prices',fetch)
    result = refresh_portfolio_prices(book,allow_stale=True)
    assert result.lots[0].market_price == Decimal(110)
    assert result.price_as_of == date.today().isoformat()


def test_historical_values_omit_target_rows_with_missing_prices(monkeypatch):
    observations = pd.DataFrame(
        {("Close", "INVENTED-A"): [10.0, 12.0, 20.0, 100.0],
         ("Close", "INVENTED_B"): [5.0, None, 10.0, 100.0]},
        index=pd.DatetimeIndex(["2025-12-30", "2026-01-01", "2026-03-23", "2026-03-25"], tz="America/New_York"),
    )
    download = MagicMock(return_value=observations)
    monkeypatch.setattr(prices.yf, "download", download)
    with clock.freeze(date(2026, 3, 31)):
        holdings = {"INVENTED A": 2.0, "INVENTED_B": 1.0}
        assert fetch_historical_values(holdings, 100.0) == {"1w": 150.0, "3mo": 125.0}
        assert fetch_historical_values(holdings, 100.0) == {"1w": 150.0, "3mo": 125.0}
    download.assert_called_once()


def test_native_split_selection_feeds_factors_events_and_both_existing_caches(monkeypatch):
    dates = pd.DatetimeIndex(["2026-04-04", "2026-04-01", "2026-04-02", "2026-04-03"])
    observations = pd.Series([3.0, 7.0, 0.5, 0.0], index=dates)
    ticker = MagicMock(return_value=SimpleNamespace(splits=observations))
    monkeypatch.setattr(prices.yf, "Ticker", ticker)
    since = date(2026, 4, 1)
    symbol = "INVENTED.A"
    expected_events = [(date(2026, 4, 2), Decimal("0.5")), (date(2026, 4, 4), Decimal("3"))]
    assert fetch_split_factors([symbol], since) == {symbol: Decimal("1.5")}
    assert fetch_split_events([symbol], since) == {symbol: expected_events}
    assert fetch_split_factors([symbol], since) == {symbol: Decimal("1.5")}
    assert fetch_split_events([symbol], since) == {symbol: expected_events}
    assert [call.args for call in ticker.call_args_list] == [(symbol,), ("INVENTED-A",)]
