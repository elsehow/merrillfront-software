"""Transport planner data to the Rust rule, order review and fee schedule."""
from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess


def binary_path():
    path = os.environ.get('MERRILLFRONT_REBALANCE_BIN')
    if path:
        return Path(path)
    from ..merrillfront_tax import binary_path as tax_binary
    return tax_binary().with_name('finplan-rebalance')


def binaries():
    return (binary_path(),)


def invoke(operation, request):
    payload = json.dumps(dict(operation=operation, request=request), allow_nan=False,
                         default=lambda x: str(x) if isinstance(x, Decimal) else _unsupported(x))
    result = subprocess.run([binary_path()], input=payload, text=True, capture_output=True)
    if result.returncode:
        raise ValueError(f'Native {operation} failed. {result.stderr.strip()}')
    return json.loads(result.stdout)


def export_order_terms(portfolio, **terms):
    """Use explicit USD evidence for staged order pricing and funding."""
    return invoke('export_order_terms', dict(
        reported_usd=dict(portfolio.cash.balances).get('USD'),
        settled_usd=dict(portfolio.cash.settled_balances).get('USD'),
        **terms,
    ))


def _unsupported(x):
    raise TypeError(type(x).__name__)
