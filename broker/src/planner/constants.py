"""Named constants for values used across the planner package."""

from decimal import Decimal

# Compatibility names; statutory values are owned by Merrillfront.
from .merrillfront_tax import parameters
_STATUTORY = parameters()
IRS_LOSS_DEDUCTION_LIMIT = _STATUTORY['loss_cap']
IRS_LOSS_DEDUCTION_LIMIT_FLOAT = float(IRS_LOSS_DEDUCTION_LIMIT)
NIIT_RATE = _STATUTORY['niit_rate']
CAN_INCLUSION_RATE = _STATUTORY['inclusion']

# Cache time-to-live durations (seconds).
CACHE_TTL_PRICES = 15 * 60        # 15 minutes — yfinance live prices
CACHE_TTL_DIVIDENDS = 24 * 60 * 60  # 24 hours — dividend rates
CACHE_TTL_HISTORICAL = 60 * 60      # 1 hour — historical portfolio values
CACHE_TTL_FX = 24 * 60 * 60         # 24 hours — USD/CAD exchange rates

# Fallback USD/CAD exchange rate when no market data is available.
# Approximate long-run average as of 2024.
DEFAULT_USD_CAD_RATE = Decimal("1.35")

# yfinance HTTP request timeout in seconds.
YFINANCE_TIMEOUT = 10
