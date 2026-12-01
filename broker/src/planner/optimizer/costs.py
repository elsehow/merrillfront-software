"""Transaction cost helpers.

Single source of truth for all txn cost calculations. Used by both
the MIP objective (objective.py) and result extraction (solver.py).
"""

from decimal import Decimal

from ..config import Config
from ..constants import ASSUMED_ORDER_SIZE
from .types import SymbolInfo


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


def _consol_txn_cost(info: SymbolInfo, config: Config) -> float:
    """Estimate transaction cost for consolidating a symbol (sell all + buy VTI).

    Uses rough assumed share prices ($50 for stocks, $200 for VTI) to estimate
    share counts for per-share commission calc. Precision doesn't matter here —
    this is a second-order nudge in the objective to penalize consolidating
    tiny positions.
    """
    avg_qty = float(info.total_mv) / max(info.lot_count, 1) / 50.0
    sell_cost = max(avg_qty * info.lot_count * float(config.commission_per_share),
                    float(config.min_commission) * info.lot_count)
    sell_spread = float(info.total_mv) * float(config.estimated_spread_pct)
    buy_cost = max(float(info.total_mv) / 200.0 * float(config.commission_per_share),
                   float(config.min_commission))
    buy_spread = float(info.total_mv) * float(config.estimated_spread_pct)
    return sell_cost + sell_spread + buy_cost + buy_spread
