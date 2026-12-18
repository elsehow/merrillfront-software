"""Courier for the rebalancing rule, which Rust decides.

The rule gives every company one target: its weight in the benchmark fund
times the household's stock. It sells what is held above target, from the lots
closest to their cost, and buys only the benchmark fund and the bond fund.
This module gathers the rule's inputs and returns its basket as a trade plan.
The order review then books the basket, reviews its companies and prices its tax.
"""
from collections import Counter
from dataclasses import replace
from decimal import Decimal
from types import SimpleNamespace

from . import clock
from .exposure import calculate_exposure, primary_class
from .instruments import NON_TRADABLE
from .optimizer.native import invoke
from .optimizer.trade_plan import BuyAction, SellAction, TradePlan
from .optimizer.types import BuyOrder
from .wash import build_recent_buys, is_wash_restricted, symbols_with_recent_loss_sales


def funds(inputs):
    """The two symbols the rule may buy: (benchmark fund, bond fund)."""
    policy, settings = inputs.composition_policy, inputs.config.rule
    if policy is None:
        raise ValueError('The rebalancing rule needs a composition policy')
    if settings is None:
        raise ValueError('State the rebalancing rule in config.yaml (`rule:`) before proposing')
    stock, bond = policy.target_fund, settings.bond_fund
    if policy.security_classes.get(stock) != 'Equity' or policy.security_classes.get(bond) != 'Bond':
        raise ValueError('The benchmark fund must be classified as stock and the bond fund as bonds')
    return stock, bond


def sellable_lots(inputs, buys):
    """The lots the rule may sell, as rows of its request.

    Left out: positions that cannot be traded or have no class, lots the caller
    blocked, lots of less than one share, a lot at a loss in either country
    whose symbol or an equivalent was bought inside the wash-sale window or is
    about to be bought, and a lot the order review could not tell from another
    (no broker lot reference and an identical twin). Rust decides which
    stock lots wait for the long-term rate.
    """
    portfolio, policy, equivalents = inputs.portfolio, inputs.composition_policy, inputs.equivalents
    today, recent = clock.today(), build_recent_buys(portfolio.lots)
    canadian = inputs.joint_tax.ca_gain_low_per_lot if inputs.joint_tax is not None else {}

    def identity(lot):
        return (lot.symbol, lot.lot_id, lot.open_date, lot.holding_period_date, lot.quantity, lot.cost_basis)

    twins = Counter(identity(lot) for lot in portfolio.lots)
    rows = []
    for i, lot in enumerate(portfolio.lots):
        asset_class = policy.security_classes.get(lot.symbol)
        if (lot.symbol in NON_TRADABLE or i in inputs.blocked_sales or lot.quantity < 1
                or lot.market_price <= 0 or asset_class not in ('Equity', 'Reit', 'Bond')):
            continue
        if (not lot.lot_id or getattr(lot, 'originating_reference', False)) and twins[identity(lot)] > 1:
            continue
        at_a_loss = lot.unrealized_pnl < 0 or canadian.get(i, 0) < 0
        if at_a_loss and (is_wash_restricted(lot.symbol, equivalents, recent, today)
                          or any(buy == lot.symbol or equivalents.are_equivalent(buy, lot.symbol) for buy in buys)):
            continue
        rows.append(dict(lot=i, symbol=lot.symbol, quantity=lot.quantity, price_usd=lot.market_price,
                         basis_usd=lot.cost_basis, holding_started=lot.holding_period_date.isoformat(),
                         bond=asset_class == 'Bond'))
    return rows


def propose(inputs, prices, quote_dates):
    """The rule's basket as (plan with its company review, whole-share orders)."""
    from .optimizer.composition import _source, prepare, review

    stock, bond = funds(inputs)
    portfolio, config, mapping = inputs.portfolio, inputs.config, inputs.mapping
    policy, settings = inputs.composition_policy, config.rule
    today = clock.today()
    # A loss realized in the last 30 days makes its symbol unbuyable (§1091).
    blocked = symbols_with_recent_loss_sales(portfolio.realized_trades, as_of=today)
    for symbol in (stock, bond):
        if symbol in blocked or symbol in NON_TRADABLE:
            raise ValueError(f'{symbol} cannot be bought now: a loss on it was realized in the last 30 days')
    packet = prepare(policy, inputs, SimpleNamespace(buy_sym_idx=(stock, bond)))
    cash = portfolio.cash.usd_balance
    basket = invoke('propose', dict(
        schema_version=1, as_of=today.isoformat(), projection=packet['request']['projection'], lots=sellable_lots(inputs, (stock, bond)),
        band={key: getattr(settings, key) for key in
              ('lower_trigger', 'lower_destination', 'upper_destination', 'upper_trigger')},
        max_gain_per_excess=settings.max_gain_per_excess, min_excess_share=settings.min_excess_share,
        trading_cost=settings.trading_cost, min_order_usd=settings.min_order_usd,
        max_company_drift_weight=policy.max_company_drift_weight,
        stock_buy=dict(symbol=stock, mark=prices[stock]), bond_buy=dict(symbol=bond, mark=prices[bond]),
        fees=dict(commission_per_share=config.commission_per_share, min_commission=config.min_commission,
                  spread_rate=config.estimated_spread_pct, limit_buffer=config.buy_limit_buffer),
        spare_cash_usd=max(Decimal(0), cash - min(config.min_cash_reserve, cash))))

    def exposure(symbol):
        return tuple(mapping.get_exposure(symbol).items())

    sells = []
    for row in basket['sells']:
        lot, shares = portfolio.lots[row['lot']], Decimal(row['shares'])
        value = lot.market_price * shares
        sells.append(SellAction(
            symbol=lot.symbol, asset_class=primary_class(lot.symbol, mapping), market_value=float(value),
            pnl=float(value - lot.cost_basis * shares / lot.quantity), lot_idx=row['lot'], action='rebal_sell',
            quantity=float(shares), exposure=exposure(lot.symbol), lot_id=lot.lot_id or None))
    orders = [BuyOrder(row['symbol'], primary_class(row['symbol'], mapping), int(Decimal(row['shares'])),
                       prices[row['symbol']], Decimal(row['limit']), Decimal(row['limit_value_usd']),
                       quote_dates.get(row['symbol'])) for row in basket['buys']]
    buys = tuple(BuyAction(o.symbol, o.asset_class, float(o.price * o.shares), exposure(o.symbol), o.shares)
                 for o in orders)
    fees = Decimal(basket['measures']['estimated_fees_usd'])
    allocation = {name: Decimal(value) for name, value in calculate_exposure(portfolio.lots, mapping).items()}
    moved = [(s.symbol, -Decimal(str(s.market_value))) for s in sells] + [(o.symbol, o.price * o.shares) for o in orders]
    for symbol, amount in moved:
        for name, weight in mapping.get_exposure(symbol).items():
            allocation[name] = allocation.get(name, Decimal(0)) + amount * weight
    allocation['Cash'] = portfolio.cash.amount - sum(amount for _, amount in moved) - fees
    plan = TradePlan(
        sells=tuple(sells), buys=buys, post_trade_allocation={k: float(v) for k, v in allocation.items()},
        cashflow_bond_floor=0.0, net_benefit=0.0, tax_alpha=0.0,
        total_losses_harvested=sum(max(-s.pnl, 0.0) for s in sells),
        total_gains_realized=sum(max(s.pnl, 0.0) for s in sells), transaction_cost=float(fees),
        solver_status='rule', rule=dict(measures=basket['measures'], below_minimum=basket['below_minimum'],
                                        outside_company_limit=basket["outside_company_limit"],
                                        # Why each lot is sold: band, company_limit or excess.
                                        reasons={str(row['lot']): row['reason'] for row in basket['sells']}),
        deferred_for_lt=tuple((row['symbol'], row['long_term_on']) for row in basket['held_back']),
        verification_context=dict(evidence=None, joint_tax=inputs.joint_tax, blocked_buys=blocked,
                                  equivalents=inputs.equivalents, expected_source_id=_source(portfolio), as_of=today))
    return review(plan, portfolio, packet), orders
