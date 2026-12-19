"""Tax evidence, request identity and receipt checks for the rule's booked basket."""

from dataclasses import asdict, replace
from decimal import Decimal
import json

from .. import clock


def _trial(model):
    year = model.year(0, 0, 0)
    year.pop('operation')
    return year


def _tax_context(model, portfolio, buy_symbols):
    from ..merrillfront_tax import canadian_pools

    fx = model.native_cad_per_usd if model.native_cad_per_usd is not None else Decimal(str(model.fx))
    native_basis = {}
    pools = canadian_pools([lot.symbol for lot in portfolio.lots] + list(buy_symbols))
    maps = (model.ca_gain_per_lot, model.ca_gain_low_per_lot, model.ca_gain_high_per_lot)
    for i, lot in enumerate(portfolio.lots):
        if model.native_cad_basis is not None:
            costs = model.native_cad_basis.get(i)
        elif all(i in gains for gains in maps):
            value = lot.market_value * fx
            costs = [value - Decimal(str(gains[i])) for gains in maps]
        else:
            costs = None
        if costs is not None:
            native_basis[i] = {'pool': pools[lot.symbol], 'costs_cad': costs}
    return {
        'owner_index': 0,
        'owner_evidenced': False,
        'reference': _trial(model),
        'low': _trial(replace(model, ca_ytd=model.ca_ytd_low)),
        'high': _trial(replace(model, ca_ytd=model.ca_ytd_high)),
        'household_evidence': None,
        'native_basis': native_basis,
        'buy_pools': {symbol: pools[symbol] for symbol in buy_symbols},
        'provenance': model.provenance,
    }


def _request_id(request):
    from .composition import _digest

    # Stored JSON object keys are strings, including source lot indices.
    return _digest(json.loads(json.dumps(request)))


def _check_receipt_status(receipt):
    if (receipt.get('schema_version') != 1
            or receipt.get('status') not in ('verified', 'limited', 'rejected')
            or not isinstance(receipt.get('violations'), list)
            or (receipt['status'] == 'rejected') != bool(receipt['violations'])):
        raise ValueError('Unexpected native rounded-basket verification receipt')


def check_receipt_binding(plan, portfolio, orders):
    """Check that the retained rounded receipt describes the displayed basket."""
    from .composition import _digest, _plan_id, _source

    receipt = plan.verification_receipt
    if not receipt:
        return
    if (receipt.get('schema_version') != 1 or receipt.get('as_of') != clock.today().isoformat()
            or receipt.get('status') not in ('verified', 'limited') or receipt.get('violations')
            or not isinstance(receipt.get('allocation'), dict)
            or not isinstance(receipt.get('booking'), dict)
            or plan.post_trade_allocation != {k: float(v) for k, v in receipt['allocation'].items()}
            or plan.transaction_cost != float(receipt['booking'].get('transaction_cost', 'nan'))
            or receipt.get('source_sha256') != _source(portfolio)
            or receipt.get('plan_sha256') != _plan_id(plan)
            or receipt.get('orders_sha256') != _digest([asdict(order) for order in orders])
            or receipt.get('receipt_sha256') != _digest({k: v for k, v in receipt.items()
                                                         if k != 'receipt_sha256'})):
        raise ValueError('Rounded basket verification is stale or invalid')
