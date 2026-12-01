"""Broker facts and transport for Merrillfront's current allocation receipt."""
from decimal import Decimal
import hashlib
from .merrillfront_trades import module
from .exposure import calculate_exposure
from . import clock


def snapshot(portfolio, config, mapping):
    if config.facts is None:
        raise ValueError('A shared household plan is required for the Plan allocation')
    shared=module('allocation')
    exposure=calculate_exposure(list(portfolio.lots),mapping)
    if set(exposure)-{'US','Developed_Intl','Emerging','Bonds'}:
        raise ValueError('Unclassified holdings prevent the Plan allocation handoff')
    equity=sum(exposure.get(k,Decimal(0)) for k in ('US','Developed_Intl','Emerging'))
    # This binds exact quantities, bases, marks and cash, not only account totals.
    book=hashlib.sha256(repr((portfolio.lots,portfolio.cash,portfolio.price_as_of)).encode()).hexdigest()
    from .joint_store import sources
    return dict(source_inputs_sha256=shared.input_revision(config.facts.plan_path),
        broker_model_sha256=shared.digest(dict(sources=sources(),config=repr(config),mapping=repr(mapping))),
        as_of=clock.today().isoformat(),book_sha256=book,price_as_of=portfolio.price_as_of,
        valuation=dict(account=config.facts.account,equity_usd=float(equity),bond_usd=float(exposure.get('Bonds',0)),cash_usd=float(portfolio.cash.amount)),
        cash_minimum_usd=float(config.min_cash_reserve),
        equity_weights={k:float(v) for k,v in config.equity_weights.items()})


def target(portfolio, config, mapping):
    return module('allocation').active_target(config.facts.plan_path,snapshot(portfolio,config,mapping))


def weights(receipt):
    return {k:Decimal(str(v)) for k,v in receipt['weights'].items()}
