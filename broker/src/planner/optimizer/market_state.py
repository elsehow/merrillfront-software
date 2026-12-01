"""Market state detection for drawdown-aware rebalancing.

PROBLEM:
    Mechanical threshold-band rebalancing buys losers and sells winners.
    During market crashes (trending down), this induces negative convexity:
    you sell safe assets to buy falling equities, amplifying drawdowns.

EVIDENCE:
    - Rattray, Granger & Harvey (2019) "Strategic Rebalancing" show that
      calendar rebalancing during crises leads to *larger* drawdowns than
      buy-and-hold. Their fix: delay rebalancing when trend signals are
      negative. They call this "strategic rebalancing."

    - Hasse & Laval (2025) "Institutional stock-bond portfolios rebalancing
      and financial stability" test rebalancing strategies on Norway's
      Sovereign Wealth Fund across business cycles. Key finding: "optimal
      strategy is periodic rebalancing EXCEPT during recessions and crises
      when buy-and-hold is best."

    - Veryzhenko (2021) finds that "during particularly turbulent periods,
      none of the existing rebalancing techniques improves tax-adjusted
      profits and risk-adjusted returns simultaneously."

SOLUTION:
    Compare the global equity market proxy (VT — Vanguard Total World Stock
    ETF) to its 52-week high. If the drawdown exceeds a threshold (default
    20%), suppress rebalancing sells. Loss harvesting and cash deployment
    into underweight classes continue — you still buy the dip with new cash,
    you just don't SELL bonds/safe assets to do it.

    Why VT? This portfolio targets global market-cap weights (60/30/10
    US/DM/EM). VT is the single-ticker proxy for that allocation. Using
    VTI would miss international drawdowns; using portfolio value directly
    would be distorted by cash inflows/outflows.

    Why 52-week high? It's a standard, stateless measure — no need to
    persist a high-water mark across runs. yfinance provides it in a
    single call. It's the same reference used by the financial press
    for "X% off highs" reporting.

    Why 20%? The conventional definition of a bear market. Rattray et al.
    find that trend-following signals (which trigger around this level)
    improve rebalancing outcomes. It's also the threshold where Adams's
    forced-selling channel becomes dangerous for leveraged or
    liquidity-constrained investors.

WHAT THIS DOES NOT DO:
    - Does not suppress loss harvesting (crashes CREATE harvesting
      opportunities — more lots go underwater).
    - Does not suppress cash buys (deploying new cash into underweight
      equities during a drawdown is buying the dip — good).
    - Does not try to time the market or predict recovery. It simply
      says: "don't sell your safe assets to rebalance into a falling
      market." When the drawdown recovers past the threshold, normal
      rebalancing resumes automatically.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class MarketDrawdown:
    """Result of a drawdown check.

    Attributes:
        current_price: Latest closing price of the market proxy (VT).
        peak_price: 52-week high of the market proxy.
        drawdown_pct: Negative float. -0.25 means 25% below the peak.
            Zero or positive means at/near highs.
        suppress_rebal: True when drawdown_pct < threshold. When True,
            the orchestrator should empty etf_rebal_lots so no
            overweight positions are sold for rebalancing purposes.
            Loss harvesting and cash buys are unaffected.
    """

    current_price: float
    peak_price: float
    drawdown_pct: float
    suppress_rebal: bool


def compute_drawdown(
    current_price: float,
    peak_price: float,
    threshold: float = -0.20,
) -> MarketDrawdown:
    """Pure function: compute drawdown and whether to suppress rebalancing.

    This is the core logic, deliberately separated from IO (price fetching)
    so it can be unit-tested with deterministic inputs.

    Args:
        current_price: Current price of the market proxy (VT).
        peak_price: 52-week high of the market proxy.
        threshold: Drawdown level that triggers rebalancing suppression.
            Default -0.20 (20% drawdown). Must be negative.
            At -0.20, a market at 80% of its peak suppresses rebalancing.
            At -0.15, suppression triggers earlier (more conservative).
            At -0.30, suppression triggers later (more aggressive).

    Returns:
        MarketDrawdown with computed drawdown and suppress flag.

    Examples:
        >>> compute_drawdown(100, 120)  # 16.7% drawdown, no suppress
        MarketDrawdown(current_price=100, peak_price=120,
                       drawdown_pct=-0.1667, suppress_rebal=False)

        >>> compute_drawdown(90, 120)   # 25% drawdown, suppress!
        MarketDrawdown(current_price=90, peak_price=120,
                       drawdown_pct=-0.25, suppress_rebal=True)
    """
    if peak_price <= 0:
        # Defensive: bad data should not trigger suppression.
        return MarketDrawdown(
            current_price=current_price,
            peak_price=peak_price,
            drawdown_pct=0.0,
            suppress_rebal=False,
        )

    drawdown_pct = (current_price - peak_price) / peak_price

    # suppress_rebal is True when drawdown exceeds threshold.
    # Example: drawdown_pct = -0.25, threshold = -0.20
    #   -0.25 < -0.20 → True → suppress rebalancing sells.
    return MarketDrawdown(
        current_price=current_price,
        peak_price=peak_price,
        drawdown_pct=drawdown_pct,
        suppress_rebal=drawdown_pct < threshold,
    )


def fetch_vt_drawdown(threshold: float = -0.20) -> MarketDrawdown:
    """Fetch VT price data from yfinance and compute current drawdown.

    This is the IO wrapper. It fetches 1 year of VT history, extracts
    the latest close and the 52-week high, then delegates to the pure
    compute_drawdown function.

    Called once per optimizer run (in the orchestrator). The yfinance
    call adds ~1-2 seconds but the optimizer already fetches prices,
    so this is negligible.

    Args:
        threshold: Passed through to compute_drawdown. Default -0.20.

    Returns:
        MarketDrawdown from compute_drawdown.

    Raises:
        RuntimeError: If yfinance returns no data for VT.
    """
    import yfinance as yf

    ticker = yf.Ticker("VT")
    hist = ticker.history(period="1y")
    if hist.empty:
        raise RuntimeError("No VT price data returned from yfinance")

    current_price = float(hist["Close"].iloc[-1])
    peak_price = float(hist["High"].max())

    return compute_drawdown(current_price, peak_price, threshold)
