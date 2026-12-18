"""Transport estimated order costs to the native fee schedule."""

from ..merrillfront_tax import _wire


def estimate_costs(config, *, lots=(), unitemized=(), buys=()):
    """Price a batch of marked lot orders and rates-only estimates."""
    from .native import invoke

    return invoke('estimate_fees', _wire(dict(
        minimum=config.min_commission, per_share=config.commission_per_share,
        spread_rate=config.estimated_spread_pct, lots=list(lots),
        unitemized=list(unitemized), buys=list(buys),
    )))
