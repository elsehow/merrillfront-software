"""Transaction cost helpers.

Estimates for the search request and the unrounded proposal. The native
order verifier calculates commissions on the grouped orders.
"""

from decimal import Decimal

from ..config import Config
from ..constants import ASSUMED_ORDER_SIZE


def _txn_cost(mv: Decimal, qty: Decimal, config: Config) -> float:
    """Compute transaction cost for one sell/harvest trade (lot-level)."""
    commission = max(float(qty) * float(config.commission_per_share), float(config.min_commission))
    spread = float(mv) * float(config.estimated_spread_pct)
    return commission + spread


def _buy_cost_rate(config: Config) -> float:
    """Per-dollar transaction cost rate for buy orders.

    Used by both the objective builder and the result extractor.
    """
    spread = float(config.estimated_spread_pct)
    comm_per_dollar = float(config.min_commission) / ASSUMED_ORDER_SIZE
    return spread + comm_per_dollar


def _unitemized_fees(info, config: Config) -> float:
    """Rates-only scenarios can supply a summary without executable gain lots."""
    if info.gaining_lots or not info.total_gain:
        return 0.
    count = max(1, info.lot_count - len(info.losing_lot_indices))
    return float(count * config.min_commission + info.total_mv * config.estimated_spread_pct)
