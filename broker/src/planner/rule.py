"""Courier for the rebalancing rule, which Rust decides.

The rule gives every company one target: its weight in the benchmark fund
times the household's stock. It sells what is held above target, from the lots
closest to their cost, and buys only the benchmark fund and the bond fund.
This module states every figure once, in one request. The rule's operation
chooses the basket, books it on the proved books, reviews its companies and
prices its tax, and returns the basket with the receipt. This module returns
them as a trade plan and the whole-share orders.
"""
from collections import Counter
from dataclasses import asdict, replace
from decimal import Decimal
from types import SimpleNamespace

from . import clock
from .exposure import primary_class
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
    """The lots the rule may sell, as `{lot, bond}` rows of its request.

    Left out: positions that cannot be traded or have no class, lots the caller
    blocked, lots of less than one share, a lot at a loss in either country
    whose symbol or an equivalent was bought inside the wash-sale window or is
    about to be bought, and a lot the books could not tell from another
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
        rows.append(dict(lot=i, bond=asset_class == 'Bond'))
    return rows


def propose(inputs, prices, quote_dates):
    """The rule's booked basket as (plan with its company review, whole-share orders).

    One request states the account, the quotes, the settings and the company
    evidence. The reply's receipt is the verifier's book of the basket the rule
    chose; a rejected receipt raises.
    """
    from .merrillfront_tax import _wire
    from .optimizer.composition import _digest, _plan_id, _source, prepare, review
    from .optimizer.errors import PostconditionViolation
    from .optimizer.validate import Violation
    from .optimizer.verify import _check_receipt_status, _request_id, _tax_context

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
    if packet['source_id'] != _source(portfolio):
        raise ValueError('Frozen composition evidence differs from the source portfolio')
    symbols = {lot.symbol for lot in portfolio.lots} | {stock, bond}
    exposures = {symbol: mapping.get_exposure(symbol) for symbol in symbols}
    recent_losses = {}
    for trade in portfolio.realized_trades:
        if trade.realized_pnl < 0:
            recent_losses.setdefault(trade.symbol, []).append(trade.trade_date.isoformat())
    cash = portfolio.cash
    request = _wire(dict(
        schema_version=1, as_of=today.isoformat(),
        cash_usd=cash.usd_balance, valued_cash_usd=cash.amount,
        settled_cash_usd=dict(cash.settled_balances).get('USD'), min_cash_reserve=config.min_cash_reserve,
        lots=[dict(symbol=lot.symbol, lot_id=lot.lot_id or None,
                   originating_reference=getattr(lot, 'originating_reference', False),
                   quantity=lot.quantity, basis_usd=lot.cost_basis, price_usd=lot.market_price,
                   acquired=lot.open_date.isoformat(), holding_started=lot.holding_period_date.isoformat(),
                   exposure=exposures[lot.symbol]) for lot in portfolio.lots],
        offered=sellable_lots(inputs, (stock, bond)),
        band={key: getattr(settings, key) for key in
              ('lower_trigger', 'lower_destination', 'upper_destination', 'upper_trigger')},
        max_gain_per_excess=settings.max_gain_per_excess, min_excess_share=settings.min_excess_share,
        trading_cost=settings.trading_cost, min_order_usd=settings.min_order_usd,
        stock_buy=dict(symbol=stock, mark=prices[stock], asset_class=primary_class(stock, mapping),
                       exposure=exposures[stock]),
        bond_buy=dict(symbol=bond, mark=prices[bond], asset_class=primary_class(bond, mapping),
                      exposure=exposures[bond]),
        fees=dict(commission_per_share=config.commission_per_share, min_commission=config.min_commission,
                  spread_rate=config.estimated_spread_pct, limit_buffer=config.buy_limit_buffer),
        recent_losses=recent_losses,
        replacement_groups={symbol: sorted(inputs.equivalents.get_equivalents(symbol)) for symbol in symbols}
        if inputs.equivalents is not None else {},
        blocked_buys=sorted(blocked), non_tradable=sorted(NON_TRADABLE),
        composition=packet['request'],
        tax=_tax_context(inputs.joint_tax, portfolio, [stock, bond]) if inputs.joint_tax is not None else None))
    reply = invoke('propose', request)
    basket, receipt = reply['basket'], reply['receipt']
    _check_receipt_status(receipt)
    if receipt['violations']:
        raise PostconditionViolation(tuple(Violation(**v) for v in receipt['violations']))

    def exposure(symbol):
        return tuple(mapping.get_exposure(symbol).items())

    sells = []
    for row in basket['sells']:
        lot = portfolio.lots[row['lot']]
        sells.append(SellAction(
            symbol=lot.symbol, asset_class=primary_class(lot.symbol, mapping),
            market_value=float(Decimal(row['value_usd'])), pnl=float(Decimal(row['gain_usd'])),
            lot_idx=row['lot'], action='rebal_sell', quantity=float(Decimal(row['shares'])),
            exposure=exposure(lot.symbol), lot_id=lot.lot_id or None))
    orders = [BuyOrder(row['symbol'], primary_class(row['symbol'], mapping), int(Decimal(row['shares'])),
                       prices[row['symbol']], Decimal(row['limit']), Decimal(row['limit_value_usd']),
                       quote_dates.get(row['symbol'])) for row in basket['buys']]
    buys = tuple(BuyAction(o.symbol, o.asset_class, float(o.price * o.shares), exposure(o.symbol), o.shares)
                 for o in orders)
    plan = TradePlan(
        sells=tuple(sells), buys=buys,
        post_trade_allocation={k: float(v) for k, v in receipt['allocation'].items()},
        total_losses_harvested=sum(max(-s.pnl, 0.0) for s in sells),
        total_gains_realized=sum(max(s.pnl, 0.0) for s in sells),
        transaction_cost=float(receipt['booking']['transaction_cost']),
        solver_status='rule', rule=dict(measures=basket['measures'], below_minimum=basket['below_minimum'],
                                        outside_company_limit=basket['outside_company_limit'],
                                        funds=[stock, bond],
                                        # Why each lot is sold: band, company_limit or excess.
                                        reasons={str(row['lot']): row['reason'] for row in basket['sells']}),
        deferred_for_lt=tuple((row['symbol'], row['long_term_on']) for row in basket['held_back']))
    receipt['request_sha256'] = _request_id(request)
    receipt['tax_context_sha256'] = _digest(request['tax']) if request['tax'] else None
    receipt['source_sha256'] = _source(portfolio)
    receipt['plan_sha256'] = _plan_id(plan)
    receipt['orders_sha256'] = _digest([asdict(order) for order in orders])
    receipt['receipt_sha256'] = _digest(receipt)
    plan = replace(plan, verification_receipt=receipt)
    return review(plan, portfolio, packet, native_result=receipt['composition']), orders
