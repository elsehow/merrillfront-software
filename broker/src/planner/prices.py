"""Live market price fetching via yfinance."""

import dataclasses
import json
import logging
import time
from datetime import datetime, timezone, timedelta
from decimal import Decimal
from pathlib import Path

from .constants import CACHE_TTL_PRICES, YFINANCE_TIMEOUT

import pandas as pd
import yfinance as yf

from .types import Portfolio
from .instruments import NON_TRADABLE
from .merrillfront_facts import read_native

from .runtime import mode, state_dir
from . import offline, clock

logger = logging.getLogger(__name__)


def _live_market():
    if mode() != 'private':
        raise ValueError('Live market access is disabled outside private mode')
    cache = state_dir() / 'yfinance'
    cache.mkdir(parents=True, exist_ok=True, mode=0o700)
    yf.set_tz_cache_location(str(cache))


class _Cache:
    """Simple JSON file cache with TTL."""

    def __init__(self, filename: str, ttl_seconds: int) -> None:
        self._filename = filename
        self._override_path = None
        self._ttl = ttl_seconds

    @property
    def _path(self):
        return self._override_path or state_dir() / self._filename

    @_path.setter
    def _path(self, value):
        self._override_path = value

    @_path.deleter
    def _path(self):
        self._override_path = None

    def load(self) -> tuple[dict, float]:
        """Load cache data and timestamp. Returns ({}, 0) on miss."""
        if offline.enabled():
            return offline.cache(self._filename)
        try:
            raw = json.loads(self._path.read_text())
            ts = raw.pop("_ts", 0)
            return raw, ts
        except (FileNotFoundError, json.JSONDecodeError):
            return {}, 0

    def save(self, data: dict) -> None:
        if offline.enabled():
            raise ValueError("Invented observation fixtures are immutable; no cache write-back")
        out = dict(data)
        out["_ts"] = time.time()
        self._path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        self._path.write_text(json.dumps(out, default=str))

    def is_fresh(self, cache_ts: float) -> bool:
        now = offline.timestamp() if offline.enabled() else time.time()
        return 0 <= now - cache_ts < self._ttl

    def clear(self) -> None:
        """Remove cache file to force reload."""
        self._path.unlink(missing_ok=True)

    def check(self, keys: list[str], *, allow_stale: bool = False) -> tuple[dict[str, str], list[str], dict]:
        """Split keys into cached hits and misses.

        Returns (hits_raw, misses, full_cache_data).
        Caller deserializes hits_raw values as needed.

        If allow_stale=True, stale cached values are returned as hits
        (misses will be empty if all keys exist in stale cache). This
        lets callers serve immediately from disk on startup.
        """
        data, ts = self.load()
        entry_times = data.get("_entry_ts", {})
        hits: dict[str, str] = {}
        misses: list[str] = []
        for key in keys:
            val = data.get(key)
            if val is not None and (self.is_fresh(entry_times.get(key, ts)) or allow_stale):
                hits[key] = val
            else:
                misses.append(key)
        return hits, misses, data

    def update(self, cache_data: dict, new_entries: dict[str, str]) -> None:
        """Merge new entries into cache_data and save."""
        previous_ts = self.load()[1]
        timestamps = dict(cache_data.get("_entry_ts", {}))
        for key in cache_data:
            if not key.startswith("_"):
                timestamps.setdefault(key, previous_ts)
        now = time.time()
        timestamps.update({key: now for key in new_entries})
        cache_data.update(new_entries)
        cache_data["_entry_ts"] = timestamps
        self.save(cache_data)


_price_cache = _Cache(".price_cache.json", CACHE_TTL_PRICES)


def _to_yfinance_symbol(symbol: str) -> str:
    """Convert IBKR symbol to yfinance format (e.g. 'BRK B' -> 'BRK-B')."""
    return symbol.replace(" ", "-")


def _build_symbol_map(symbols: list[str]) -> tuple[list[str], dict[str, str]]:
    """Build yfinance symbol list and yf→IBKR reverse mapping."""
    yf_symbols = [_to_yfinance_symbol(s) for s in symbols]
    yf_to_ibkr = dict(zip(yf_symbols, symbols))
    return yf_symbols, yf_to_ibkr


def _extract_closes(df: pd.DataFrame, yf_symbols: list[str]) -> dict[str, float]:
    """Normalize yfinance Close prices regardless of single/multi-symbol shape.

    Returns {yf_symbol: price} for symbols with valid data.
    """
    if df.empty or "Close" not in df.columns:
        return {}
    if len(yf_symbols) == 1:
        price = float(df["Close"].iloc[-1].item())
        return {yf_symbols[0]: price} if pd.notna(price) and price > 0 else {}
    close_row = df["Close"].iloc[-1]
    return {
        sym: float(close_row[sym])
        for sym in yf_symbols
        if sym in close_row.index and not pd.isna(close_row[sym]) and close_row[sym] > 0
    }


def fetch_prices(symbols: list[str], *, allow_stale: bool = False) -> dict[str, Decimal]:
    """Fetch current market prices for the given symbols.

    Uses yfinance to fetch closing prices in a single batched request.
    Results are cached on disk for 15 minutes.

    Args:
        symbols: List of ticker symbols to fetch prices for.
        allow_stale: If True, return stale cached prices without refetching.
            Useful on startup to avoid blocking for 2+ minutes.

    Returns:
        Dict mapping symbol to current price as Decimal.
        Symbols that couldn't be fetched are omitted (with stderr warning).
    """
    if not symbols:
        return {}

    hits, symbols_to_fetch, cache_data = _price_cache.check(symbols, allow_stale=allow_stale)
    prices: dict[str, Decimal] = {
        sym: Decimal(v[0]) if isinstance(v, list) else Decimal(v)
        for sym, v in hits.items()
    }

    if not symbols_to_fetch:
        logger.info("Using cached prices for %d symbols.", len(symbols))
        return prices

    logger.info("Fetching prices for %d symbols...", len(symbols_to_fetch))

    yf_symbols, yf_to_ibkr = _build_symbol_map(symbols_to_fetch)

    # Yahoo's metadata-cache initialization can race across worker threads.
    # Fetch serially inside the batch; subsequent page loads use the price cache.
    _live_market()
    df = yf.download(yf_symbols, period="1d", progress=False, threads=False, timeout=YFINANCE_TIMEOUT)
    raw_closes = _extract_closes(df, yf_symbols)

    fetched: dict[str, Decimal] = {}
    for yf_sym, price in raw_closes.items():
        fetched[yf_to_ibkr[yf_sym]] = Decimal(str(round(price, 2)))

    quote_date = str(df.index[-1].date()) if not df.empty else None
    _price_cache.update(cache_data, {sym: [str(p), quote_date] for sym, p in fetched.items()})
    prices.update(fetched)

    missing = set(symbols) - set(prices.keys())
    if missing:
        logger.warning("No price data for: %s", ", ".join(sorted(missing)))

    return prices


def refresh_portfolio_prices(portfolio: Portfolio, *, allow_stale: bool = False) -> Portfolio:
    """Return a new Portfolio with fresh market prices from yfinance.

    Fetches current prices for all symbols in the portfolio and returns
    a new Portfolio with updated TaxLot.market_price values. If a symbol
    can't be fetched, keeps the original CSV price.

    Args:
        portfolio: Portfolio loaded from CSV with potentially stale prices.
        allow_stale: If True, use stale cached prices without refetching.

    Returns:
        New Portfolio with updated market prices.
    """
    symbols = list({lot.symbol for lot in portfolio.lots} - NON_TRADABLE)
    before_refresh = dict(symbols=symbols, today=clock.today().isoformat(),
                          export_date=portfolio.export_date.isoformat() if portfolio.export_date else None)
    cached, _ = _price_cache.load()
    obsolete = read_native('market', 'obsolete-marks', '-', body=dict(before_refresh, cached=cached))
    if obsolete:
        for symbol in obsolete:
            cached.pop(symbol, None)
        _price_cache.save(cached)
    prices = fetch_prices(symbols, allow_stale=allow_stale)
    cached, _ = _price_cache.load()
    marks = read_native('market', 'select-marks', '-', body=dict(
        before_refresh, cached=cached, prices={symbol: str(price) for symbol, price in prices.items()},
    ))

    new_lots = tuple(
        dataclasses.replace(lot, market_price=Decimal(marks['prices'][lot.symbol]))
        if lot.symbol in marks['prices'] else lot
        for lot in portfolio.lots
    )
    return dataclasses.replace(portfolio, lots=new_lots,
                               price_as_of=marks['price_as_of'],
                               data_warnings=portfolio.data_warnings + tuple(marks['warnings']))
