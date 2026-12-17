"""Transport estimated order costs to the native fee schedule."""

from decimal import Decimal

from ..merrillfront_tax import _wire


def estimate_costs(config, *, lots=(), unitemized=(), buys=()):
    """Price a batch of marked lot orders and rates-only estimates."""
    from .native import invoke

    return invoke('estimate_fees', _wire(dict(
        minimum=config.min_commission, per_share=config.commission_per_share,
        spread_rate=config.estimated_spread_pct, lots=list(lots),
        unitemized=list(unitemized), buys=list(buys),
    )))


def unitemized_order(info):
    """Translate a rates-only consolidation summary to an estimated order count."""
    if info.gaining_lots or not info.total_gain:
        return 0, 0
    return info.total_mv, max(1, info.lot_count - len(info.losing_lot_indices))


def _txn_cost(mv: Decimal, qty: Decimal, config) -> float:
    return float(estimate_costs(config, lots=[(mv, qty, 1)])['total'])


def _buy_cost_rate(config) -> float:
    return float(estimate_costs(config)['buy_rate'])
