"""Named constants for values used across the planner package."""

# Compatibility names; statutory values are owned by Merrillfront.
from .merrillfront_tax import parameters
_STATUTORY = parameters()
NIIT_RATE = _STATUTORY['niit_rate']
CAN_INCLUSION_RATE = _STATUTORY['inclusion']
