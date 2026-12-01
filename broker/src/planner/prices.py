"""Live market price fetching via yfinance."""

import dataclasses
import json
import logging
import time
from datetime import date, datetime, timezone, timedelta
from decimal import Decimal
from pathlib import Path

from .constants import CACHE_TTL_DIVIDENDS, CACHE_TTL_FX, CACHE_TTL_HISTORICAL, CACHE_TTL_PRICES, YFINANCE_TIMEOUT

import pandas as pd
import yfinance as yf

from .types import Portfolio
from .instruments import NON_TRADABLE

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


def _nearest_prior(target: date, sorted_dates: list[date]) -> date | None:
    """Find the nearest date <= target from a sorted list, or the earliest available."""
    prior = [d for d in sorted_dates if d <= target]
    if prior:
        return prior[-1]
    if sorted_dates:
        return sorted_dates[0]
    return None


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


_div_cache = _Cache(".div_rate_cache.json", CACHE_TTL_DIVIDENDS)


def _fetch_annual_dividend(ticker, ibkr_sym: str) -> Decimal | None:
    """Extract trailing 12-month dividend from a yfinance Ticker."""
    if ticker is None:
        return None
    divs = ticker.dividends
    if divs is None or len(divs) == 0:
        return None
    one_year_ago = pd.Timestamp.now(tz=divs.index.tz) - pd.DateOffset(years=1)
    recent = divs[divs.index >= one_year_ago]
    annual = float(recent.sum()) if len(recent) > 0 else 0.0
    if annual > 0:
        return Decimal(str(round(annual, 4)))
    return None


def fetch_dividend_rates(symbols: list[str]) -> dict[str, Decimal]:
    """Fetch trailing annual dividend per share for the given symbols.

    Uses yfinance Ticker.dividends summed over trailing 12 months.
    Results are cached on disk for 24 hours.

    Returns:
        Dict mapping symbol to trailing annual dividend per share as Decimal.
        Symbols with no dividend data are omitted.
    """
    if not symbols:
        return {}

    hits, symbols_to_fetch, cache_data = _div_cache.check(symbols)
    rates: dict[str, Decimal] = {
        sym: Decimal(v) for sym, v in hits.items() if v != "null"
    }

    if not symbols_to_fetch:
        logger.info("Using cached dividend rates for %d symbols.", len(symbols))
        return rates

    logger.info("Fetching dividend rates for %d symbols...", len(symbols_to_fetch))

    yf_symbols, yf_to_ibkr = _build_symbol_map(symbols_to_fetch)

    new_entries: dict[str, str] = {}
    try:
        _live_market()
        tickers = yf.Tickers(" ".join(yf_symbols))
        for yf_sym, ibkr_sym in yf_to_ibkr.items():
            try:
                ticker = tickers.tickers.get(yf_sym)
                annual = _fetch_annual_dividend(ticker, ibkr_sym)
                if annual is not None:
                    rates[ibkr_sym] = annual
                    new_entries[ibkr_sym] = str(annual)
                else:
                    new_entries[ibkr_sym] = "null"
            except (ValueError, KeyError, AttributeError, TypeError) as e:
                logger.warning("Dividend fetch failed for %s: %s", ibkr_sym, e)
                new_entries[ibkr_sym] = "null"
    except (OSError, ValueError) as e:
        logger.warning("Batch dividend fetch failed: %s", e)

    _div_cache.update(cache_data, new_entries)
    logger.info("Fetched dividend rates for %d symbols.", len(rates))
    return rates


_hist_cache = _Cache(".hist_cache.json", CACHE_TTL_HISTORICAL)


def fetch_historical_values(
    holdings: dict[str, float],
    cash: float,
) -> dict[str, float]:
    """Compute portfolio value at historical points: 1w, 3mo, YTD, etc.

    Args:
        holdings: {symbol: quantity} for current positions
        cash: current cash balance (assumed constant)

    Returns:
        Dict with keys '1w', '3mo', 'ytd', etc. → portfolio value at that date.
        Missing dates (weekends, holidays) use nearest prior trading day.
    """
    if not holdings:
        return {}

    import hashlib
    book_key = hashlib.sha256(json.dumps([holdings, cash], sort_keys=True).encode()).hexdigest()
    cache_data, cache_ts = _hist_cache.load()
    if cache_data.get("_book") == book_key and _hist_cache.is_fresh(cache_ts):
        return {k: v for k, v in cache_data.items() if not k.startswith("_")}

    symbols = list(holdings.keys())
    yf_symbols, yf_to_ibkr = _build_symbol_map(symbols)

    logger.info("Fetching 1-year history for %d symbols...", len(symbols))

    try:
        _live_market()
        df = yf.download(yf_symbols, period="1y", progress=False, timeout=YFINANCE_TIMEOUT)
        if df.empty:
            return {}

        # Normalize single/multi-symbol Close format
        if len(yf_symbols) == 1:
            closes = df[["Close"]].rename(columns={"Close": yf_symbols[0]})
        else:
            closes = df["Close"]

        today = pd.Timestamp.now().normalize()
        targets = {
            "1w": today - pd.DateOffset(weeks=1),
            "3mo": today - pd.DateOffset(months=3),
            "6mo": today - pd.DateOffset(months=6),
            "ytd": pd.Timestamp(today.year, 1, 1),
        }

        result = {}
        for label, target_date in targets.items():
            mask = closes.index <= target_date
            if not mask.any():
                continue
            row = closes.loc[mask].iloc[-1]

            value = cash
            complete = True
            for yf_sym in yf_symbols:
                ibkr_sym = yf_to_ibkr[yf_sym]
                price = row.get(yf_sym)
                if price is not None and not pd.isna(price):
                    value += float(price) * holdings[ibkr_sym]
                else:
                    complete = False
            if complete:
                result[label] = round(value, 2)

        _hist_cache.save({**result, "_book": book_key})
        logger.info("Historical values computed for %d periods.", len(result))
        return result

    except (OSError, ValueError, KeyError) as e:
        logger.warning("Historical fetch failed: %s", e)
        return {}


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
    # A new holdings snapshot must never be repriced with an older cache.
    # Startup may reuse recent quotes, but not an undated/month-old mark.
    cached, _ = _price_cache.load()
    minimum = max(portfolio.export_date or date.min, clock.today() - timedelta(days=3))
    obsolete = []
    for symbol in symbols:
        row = cached.get(symbol)
        try:
            quoted = date.fromisoformat(str(row[1])[:10]) if isinstance(row, list) else date.min
        except (ValueError, IndexError):
            quoted = date.min
        if quoted < minimum or quoted > clock.today():
            obsolete.append(symbol)
    if obsolete:
        for symbol in obsolete:
            cached.pop(symbol, None)
        _price_cache.save(cached)
    prices = fetch_prices(symbols, allow_stale=allow_stale)
    # Reject provider/cache dates older than the broker snapshot too.
    refreshed, _ = _price_cache.load()
    for symbol in list(prices):
        row = refreshed.get(symbol)
        if (portfolio.export_date and isinstance(row, list) and len(row) > 1
                and str(row[1])[:10] < portfolio.export_date.isoformat()):
            prices.pop(symbol)

    new_lots = tuple(
        dataclasses.replace(lot, market_price=prices.get(lot.symbol, lot.market_price))
        for lot in portfolio.lots
    )

    cached, _ = _price_cache.load()
    dates = []
    warnings = list(portfolio.data_warnings)
    for symbol in symbols:
        row = cached.get(symbol)
        quoted = row[1] if isinstance(row, list) and len(row) > 1 else None
        if symbol in prices and quoted:
            dates.append(str(quoted))
        else:
            warnings.append(f"Quote date unavailable for {symbol}; using an undated cache or export mark.")
    return dataclasses.replace(portfolio, lots=new_lots,
                               price_as_of=min(dates) if len(dates) == len(symbols) and dates else None,
                               data_warnings=tuple(warnings))


_fx_cache = _Cache(".fx_cache.json", CACHE_TTL_FX)

# USD per CAD has stayed inside (0.9, 1.8) for fifty years. Anything outside
# is a corrupt cache or an inverted quote, never a market — the 2026-08
# incident cached 0.006 for 971 dates and every CAD figure went with it.
FX_USD_CAD_BAND = (Decimal("0.9"), Decimal("1.8"))


class FxRateOutOfBand(RuntimeError):
    """A USD/CAD rate outside FX_USD_CAD_BAND. Deliberately not a ValueError:
    fetch_fx_rates swallows those and degrades, and this must not degrade."""


def _check_fx_band(rates: dict[date, Decimal], source: str) -> None:
    lo, hi = FX_USD_CAD_BAND
    bad = {d: r for d, r in rates.items() if not (lo < r < hi)}
    if bad:
        d, r = min(bad.items())
        raise FxRateOutOfBand(
            f"USD/CAD {r} on {d} from {source} is outside ({lo}, {hi}) — "
            f"{len(bad)} such date(s). If the source is the cache, delete "
            ".fx_cache.json and refetch; if it is yfinance, do not price "
            "anything in CAD until it is understood.")


def _parse_fx_row(row) -> float | None:
    """Extract a positive Close value from a DataFrame row."""
    close = row["Close"]
    if hasattr(close, "item"):
        close = close.item()
    close = float(close)
    return close if close > 0 else None


def fetch_fx_rates(dates: list[date]) -> dict[date, Decimal]:
    """Fetch historical USD/CAD exchange rates for given dates.

    Uses yfinance for CADUSD=X (inverse of what we want), then inverts
    to get CAD per 1 USD. Results are cached on disk.

    For dates where the market was closed (weekends/holidays), the nearest
    prior available rate is used.
    """
    if not dates:
        return {}

    date_keys = [d.isoformat() for d in dates]
    hits, keys_to_fetch, cache_data = _fx_cache.check(date_keys)
    rates: dict[date, Decimal] = {
        date.fromisoformat(k): Decimal(v) for k, v in hits.items()
    }
    _check_fx_band(rates, ".fx_cache.json")
    dates_to_fetch = [date.fromisoformat(k) for k in keys_to_fetch]

    if not dates_to_fetch:
        logger.info("Using cached FX rates for %d dates.", len(dates))
        return rates

    min_date = min(dates_to_fetch)
    max_date = max(dates_to_fetch)
    start = pd.Timestamp(min_date) - pd.DateOffset(days=7)
    end = pd.Timestamp(max_date) + pd.DateOffset(days=1)

    logger.info("Fetching USD/CAD rates for %d dates...", len(dates_to_fetch))

    try:
        _live_market()
        df = yf.download("CADUSD=X", start=start, end=end, progress=False, timeout=YFINANCE_TIMEOUT)
        if df.empty:
            logger.warning("No FX data returned from yfinance.")
            return rates

        available: dict[date, Decimal] = {}
        for idx, row in df.iterrows():
            d = idx.date() if hasattr(idx, "date") else idx
            close = _parse_fx_row(row)
            if close is not None:
                available[d] = Decimal(str(round(1.0 / close, 6)))
        _check_fx_band(available, "yfinance CADUSD=X")

        sorted_available = sorted(available.keys())
        for d in dates_to_fetch:
            match = _nearest_prior(d, sorted_available) if d not in available else d
            if match is not None:
                rates[d] = available[match]

        _fx_cache.update(cache_data, {d.isoformat(): str(r) for d, r in rates.items()})

        logger.info("Fetched FX rates for %d dates.", len(rates))
    except (OSError, ValueError, KeyError) as e:
        logger.warning("FX rate fetch failed: %s", e)

    return rates


# ---------------------------------------------------------------------------
# Share splits
# ---------------------------------------------------------------------------

_split_cache = _Cache(".split_cache.json", CACHE_TTL_HISTORICAL)


def fetch_split_factors(symbols: list[str], since: date) -> dict[str, Decimal]:
    """Cumulative share-split multiplier per symbol since a date.

    Returns {symbol: factor} where factor is the product of all split
    ratios strictly after `since` (2 for one 2:1 split; 1 when no splits).
    Used to restate the ACB-reset snapshot's reset-date share units into
    today's units (e.g. SCHF's post-2022 split doubled share counts and
    halved per-share basis; total cost is invariant).

    Symbols yfinance can't resolve fall back to a factor of 1 with a
    warning — wrong only if a delisted symbol also split after `since`,
    which the reconciliation against IBKR lot bases would surface.
    """
    factors: dict[str, Decimal] = {}
    keys = [f"{sym}:{since.isoformat()}" for sym in symbols]
    hits, keys_to_fetch, cache_data = _split_cache.check(keys)
    for k, v in hits.items():
        factors[k.split(":", 1)[0]] = Decimal(v)

    to_fetch = [k.split(":", 1)[0] for k in keys_to_fetch]
    if not to_fetch:
        return factors

    logger.info("Fetching split history for %d symbols...", len(to_fetch))
    fetched: dict[str, Decimal] = {}
    for sym in to_fetch:
        factor = Decimal("1")
        try:
            _live_market()
            splits = yf.Ticker(sym).splits  # Series: date -> ratio
            for idx, ratio in splits.items():
                d = idx.date() if hasattr(idx, "date") else idx
                if d > since and float(ratio) > 0:
                    factor *= Decimal(str(float(ratio)))
        except Exception as e:  # yfinance raises broadly; degrade per-symbol
            logger.warning("Split fetch failed for %s: %s", sym, e)
        fetched[sym] = factor
        factors[sym] = factor

    _split_cache.update(
        cache_data,
        {f"{sym}:{since.isoformat()}": str(f) for sym, f in fetched.items()},
    )
    return factors


_split_events_cache = _Cache(".split_events_cache.json", CACHE_TTL_HISTORICAL)


def fetch_split_events(
    symbols: list[str], since: date,
) -> dict[str, list[tuple[date, Decimal]]]:
    """Dated share-split events per symbol since a date.

    Returns {symbol: [(split_date, ratio), ...]} sorted by date, empty
    list when a symbol has no splits after `since`. The exact ACB replay
    inserts these into its event timeline so pool share counts stay in
    the same units as the (contemporaneous-unit) trade records.

    Symbols yfinance can't resolve (delisted, merged away) fall back to
    no-events with a warning: wrong only if such a symbol also split
    inside its activity window, which the replay's terminal
    reconciliation would surface as a share-count mismatch. Fetches run
    on a small thread pool — the first call for the full ~700-symbol
    history takes minutes; the disk cache makes later calls instant.
    """
    from concurrent.futures import ThreadPoolExecutor

    events: dict[str, list[tuple[date, Decimal]]] = {}
    keys = [f"{sym}:{since.isoformat()}" for sym in symbols]
    hits, keys_to_fetch, cache_data = _split_events_cache.check(keys)
    for k, v in hits.items():
        sym = k.split(":", 1)[0]
        events[sym] = [
            (date.fromisoformat(d), Decimal(r))
            for d, r in json.loads(v)
        ]

    to_fetch = [k.split(":", 1)[0] for k in keys_to_fetch]
    if not to_fetch:
        return events

    logger.info("Fetching split events for %d symbols...", len(to_fetch))

    def one(sym: str) -> tuple[str, list[tuple[date, Decimal]]]:
        evs: list[tuple[date, Decimal]] = []
        try:
            # yfinance wants dash notation for share classes ("BRK-B").
            _live_market()
            splits = yf.Ticker(sym.replace(" ", "-").replace(".", "-")).splits
            for idx, ratio in splits.items():
                d = idx.date() if hasattr(idx, "date") else idx
                if d > since and float(ratio) > 0:
                    evs.append((d, Decimal(str(float(ratio)))))
        except Exception as e:  # yfinance raises broadly; degrade per-symbol
            logger.warning("Split-event fetch failed for %s: %s", sym, e)
        return sym, sorted(evs)

    with ThreadPoolExecutor(max_workers=8) as pool:
        for sym, evs in pool.map(one, to_fetch):
            events[sym] = evs

    _split_events_cache.update(cache_data, {
        f"{sym}:{since.isoformat()}": json.dumps(
            [(d.isoformat(), str(r)) for d, r in events[sym]])
        for sym in to_fetch
    })
    return events
