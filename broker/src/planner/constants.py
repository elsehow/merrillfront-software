"""Named constants for values used across the planner package."""

# Compatibility names; statutory values are owned by Merrillfront.
from .merrillfront_tax import parameters
_STATUTORY = parameters()
IRS_LOSS_DEDUCTION_LIMIT = _STATUTORY['loss_cap']
IRS_LOSS_DEDUCTION_LIMIT_FLOAT = float(IRS_LOSS_DEDUCTION_LIMIT)
NIIT_RATE = _STATUTORY['niit_rate']
CAN_INCLUSION_RATE = _STATUTORY['inclusion']

# Cache time-to-live durations (seconds).
CACHE_TTL_PRICES = 15 * 60        # 15 minutes — yfinance live prices

# yfinance HTTP request timeout in seconds.
YFINANCE_TIMEOUT = 10
