"""Supply dated funding requests to the shared Rust order reviewer."""
from datetime import date
from decimal import Decimal

from .native import invoke


def _schedule(outflows, inflows, as_of, *, horizon=None, cash=0, minimum=0):
    def events(flows):
        return [(flow.target_date.isoformat(), flow.amount) for flow in flows]

    return invoke('review', dict(
        kind='cashflow', as_of=as_of.isoformat(), horizon_months=horizon,
        cash=cash, minimum=minimum, inflows=events(inflows), outflows=events(outflows),
    ))


def compute_cashflow_bond_reserve(outflows, inflows, as_of, horizon_months=12):
    """Preserve bond overweight for bills through the inclusive planning horizon."""
    return Decimal(_schedule(outflows, inflows, as_of, horizon=horizon_months)['total'])


def future_sales(portfolio, config, as_of):
    """Use all future bills and the cash available above the account minimum."""
    if not config.future_cash_needs:
        return Decimal(0), ()
    result = _schedule(config.future_cash_needs, config.expected_cash_inflows, as_of,
                       cash=portfolio.cash.usd_balance, minimum=config.min_cash_reserve)
    return Decimal(result['total']), tuple(
        (date.fromisoformat(day), Decimal(amount)) for day, amount in result['sales']
    )
