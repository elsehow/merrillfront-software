"""Named constants for values used across the planner package."""

from decimal import Decimal

# Compatibility names; statutory values are owned by Merrillfront.
from .merrillfront_tax import parameters
_STATUTORY = parameters()
IRS_LOSS_DEDUCTION_LIMIT = _STATUTORY['loss_cap']
IRS_LOSS_DEDUCTION_LIMIT_FLOAT = float(IRS_LOSS_DEDUCTION_LIMIT)
NIIT_RATE = _STATUTORY['niit_rate']
CAN_INCLUSION_RATE = _STATUTORY['inclusion']

# Daryanani (2008) opportunistic rebalancing: a class is overweight when
# actual allocation exceeds target by more than 20% relative band.
REBAL_DRIFT_BAND = 0.20

# Expected annual portfolio return — FALLBACK only.
# When CMA is loaded in config.yaml, the solver computes portfolio_mu
# from CMA at target weights automatically. This constant is used only
# when CMA is unavailable.
EXPECTED_RETURN = 0.06

# Assumed typical buy order size for estimating per-dollar commission.
# min_commission / ASSUMED_ORDER_SIZE ≈ per-dollar commission cost.
ASSUMED_ORDER_SIZE = 5000.0

# Solver tiebreaker rewarding deployed cash (per dollar of buys), so the
# optimizer doesn't leave sell proceeds idle when all classes are within
# their drift bands. Pure nudge, not economics — _extract_results strips
# it from the reported net_benefit / tax_alpha.
CASH_DRAG_RATE = 0.001

# Cache time-to-live durations (seconds).
CACHE_TTL_PRICES = 15 * 60        # 15 minutes — yfinance live prices
CACHE_TTL_DIVIDENDS = 24 * 60 * 60  # 24 hours — dividend rates
CACHE_TTL_HISTORICAL = 60 * 60      # 1 hour — historical portfolio values
CACHE_TTL_FX = 24 * 60 * 60         # 24 hours — USD/CAD exchange rates

# Fallback USD/CAD exchange rate when no market data is available.
# Approximate long-run average as of 2024.
DEFAULT_USD_CAD_RATE = Decimal("1.35")

NEAR_LT_THRESHOLD_DAYS = 90  # Lots within this many days of LT use LT rate in optimizer

# MIP solver timeout in seconds.
SOLVER_TIMEOUT = 300

# The solve that proves how close a plan is to the optimum gets longer,
# and stops once the plan is within this many dollars of the best
# possible. A dollar gap means the same on a small book and a large one.
PROOF_TIMEOUT = 900
PROOF_ABS_GAP = 0.20

# yfinance HTTP request timeout in seconds.
YFINANCE_TIMEOUT = 10
