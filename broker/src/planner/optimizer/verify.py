"""Transport rounded orders and their source evidence to the native verifier."""

from dataclasses import asdict, replace
from decimal import Decimal

from .. import clock
from ..instruments import NON_TRADABLE
from ..merrillfront_tax import _wire


def freeze_evidence(problem):
    """Retain the constraint inputs before solver extraction and share rounding."""
    actions = {}

    def add(lots, *names):
        for lot in lots:
            actions.setdefault(lot.idx, set()).update(names)

    add(problem.etf_loss_lots, 'sell', 'swap')
    add(problem.stk_loss_lots, 'harvest')
    add(problem.etf_rebal_lots, 'rebal_sell')
    consolidate = [
        lot for info in problem.symbol_infos.values()
        for lot in (*info.gaining_lots, *(problem.stk_loss_lots[i]
                                        for i in info.losing_lot_indices))
    ]
    add(consolidate, 'consolidate')
    return {
        'equity_range': problem.equity_range,
        'blocked_sales': sorted(problem.blocked_sales),
        'sale_actions': {idx: sorted(names) for idx, names in actions.items()},
        'blocked_loss_lots': sorted({lot.idx for lot in (
            *problem.etf_loss_lots, *problem.stk_loss_lots, *problem.etf_rebal_lots,
            *consolidate) if lot.wash_restricted}),
        'buy_classes': dict(problem.buy_symbols_list),
        'harvest_classes': sorted({name for lot in problem.etf_loss_lots
                                   for name, weight in (lot.exposure or ((lot.asset_class, 1),))
                                   if weight > 0}),
        'required_exits': sorted(problem.required_exits),
        'target': problem.target_pct,
        'target_forward': problem.target_forward_pct,
        'drift_band': problem.drift_band,
        'bond_floor': problem.cashflow_bond_floor,
        'allocation_anchor': problem.allocation_anchor,
    }


def _trial(model):
    year = model.year(0, 0, 0)
    year.pop('operation')
    return year


def _tax_context(model, portfolio, buy_symbols):
    from ..acb_reset import _canon

    fx = model.native_cad_per_usd if model.native_cad_per_usd is not None else Decimal(str(model.fx))
    native_basis = {}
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
            native_basis[i] = {'pool': _canon(lot.symbol), 'costs_cad': costs}
    return {
        'owner_index': 0,
        'owner_evidenced': False,
        'reference': _trial(model),
        'low': _trial(replace(model, ca_ytd=model.ca_ytd_low)),
        'high': _trial(replace(model, ca_ytd=model.ca_ytd_high)),
        'household_evidence': None,
        'native_basis': native_basis,
        'buy_pools': {symbol: _canon(symbol) for symbol in buy_symbols},
        'provenance': model.provenance,
    }


def build_request(plan, portfolio, config, mapping, *, orders=(), problem=None,
                  evidence=None, joint_tax=None, target=None, blocked_buys=frozenset(),
                  as_of=None, composition_model=None, equivalents=None, expected_source_id=None, frozen_marks=None):
    """Use frozen quotes and quantities already supplied to the order adapter."""
    from .composition import _source

    if expected_source_id is not None and (expected_source_id != _source(portfolio) or as_of != clock.today()):
        raise ValueError('Frozen verifier portfolio or evaluation date changed')
    if problem is not None:
        evidence = freeze_evidence(problem)
        joint_tax = problem.joint_tax if joint_tax is None else joint_tax
        composition_model = problem.composition_model if composition_model is None else composition_model
    if evidence is not None and target is not None and dict(evidence['target']) != dict(target):
        raise ValueError('Frozen verifier target differs from the rounded proposal target')

    symbols = {lot.symbol for lot in portfolio.lots}
    symbols.update(order.symbol for order in orders)
    exposures = {symbol: mapping.get_exposure(symbol) for symbol in symbols}
    as_of = as_of or clock.today()
    recent_losses = {}
    for trade in portfolio.realized_trades:
        if trade.realized_pnl < 0:
            recent_losses.setdefault(trade.symbol, []).append(trade.trade_date.isoformat())
    packet = composition_model
    if packet is None and plan.composition_review:
        packet = plan.composition_review['packet']
    if packet is not None and packet['source_id'] != _source(portfolio):
        raise ValueError('Frozen composition evidence differs from the source portfolio')

    def at_source(sell):
        return portfolio.lots[sell.lot_idx] if 0 <= sell.lot_idx < len(portfolio.lots) else None

    def action_exposure(action):
        return dict(action.exposure or ((action.asset_class, Decimal(1)),))

    return _wire({
        'schema_version': 1,
        'as_of': as_of.isoformat(),
        'cash_usd': portfolio.cash.usd_balance,
        'valued_cash_usd': portfolio.cash.amount,
        'settled_cash_usd': dict(portfolio.cash.settled_balances).get('USD'),
        'min_cash_reserve': config.min_cash_reserve,
        'lots': [{
            'symbol': lot.symbol, 'lot_id': lot.lot_id or None,
            'originating_reference': getattr(lot, 'originating_reference', False),
            'quantity': lot.quantity, 'basis_usd': lot.cost_basis,
            'price_usd': lot.market_price, 'acquired': lot.open_date.isoformat(),
            'holding_started': lot.holding_period_date.isoformat(),
            'exposure': exposures[lot.symbol],
        } for lot in portfolio.lots],
        'sells': [{
            'lot': sell.lot_idx, 'lot_id': getattr(sell, 'lot_id', (source.lot_id or None) if source else None),
            'symbol': sell.symbol, 'action': sell.action, 'quantity': sell.quantity,
            'value': sell.market_value, 'pnl': sell.pnl, 'exposure': action_exposure(sell),
        } for sell in plan.sells for source in [at_source(sell)]],
        'buys': [{
            'symbol': buy.symbol, 'asset_class': buy.asset_class, 'quantity': buy.quantity or 0,
            'value': buy.dollars, 'exposure': action_exposure(buy),
        } for buy in plan.buys],
        'frozen_marks': frozen_marks,
        'orders': [{
            'symbol': order.symbol, 'asset_class': order.asset_class, 'shares': order.shares,
            'mark': order.price, 'limit': order.limit_price,
            'limit_value': order.dollars, 'exposure': exposures[order.symbol],
        } for order in orders],
        'fees': {
            'commission_per_share': config.commission_per_share,
            'min_commission': config.min_commission,
            'spread_rate': config.estimated_spread_pct,
            'limit_buffer': config.buy_limit_buffer,
        },
        'reported': {
            'gross_gains': plan.total_gains_realized,
            'gross_losses': plan.total_losses_harvested,
            'bond_floor': plan.cashflow_bond_floor,
            'allocation_anchor': plan.allocation_anchor,
        },
        'recent_losses': recent_losses,
        'replacement_groups': {symbol: sorted(equivalents.get_equivalents(symbol))
                               for symbol in symbols} if equivalents is not None else {},
        'blocked_buys': sorted(blocked_buys),
        'non_tradable': sorted(NON_TRADABLE),
        'evidence': evidence,
        'composition': packet['request'] if packet else None,
        'tax': _tax_context(joint_tax, portfolio, [o.symbol for o in orders]) if joint_tax is not None else None,
    })


def finalize_plan(plan, portfolio, config, mapping, **facts):
    """Use the verifier's marked allocation and fee estimate for the rounded plan."""
    from .composition import _digest, _plan_id, _source
    from .native import invoke

    request = build_request(plan, portfolio, config, mapping, **facts)
    receipt = invoke('finalize', request)
    if (receipt.get('schema_version') != 1
            or receipt.get('status') not in ('verified', 'limited', 'rejected')
            or not isinstance(receipt.get('violations'), list)
            or (receipt['status'] == 'rejected') != bool(receipt['violations'])):
        raise ValueError('Unexpected native rounded-basket verification receipt')
    if receipt['violations']:
        from .errors import PostconditionViolation
        from .validate import Violation
        raise PostconditionViolation(tuple(Violation(**v) for v in receipt['violations']))

    # Bind the receipt to the emitted plan, including the native fee estimate.
    plan = replace(plan, transaction_cost=float(receipt['booking']['transaction_cost']),
                   post_trade_allocation={k: float(v) for k, v in receipt['allocation'].items()})
    receipt['request_sha256'] = _digest(request)
    receipt['tax_context_sha256'] = _digest(request['tax']) if request['tax'] else None
    receipt['source_sha256'] = _source(portfolio)
    receipt['plan_sha256'] = _plan_id(plan)
    receipt['orders_sha256'] = _digest([asdict(order) for order in facts.get('orders', ())])
    receipt['receipt_sha256'] = _digest(receipt)
    return replace(plan, verification_receipt=receipt)


def check_receipt_binding(plan, portfolio, orders):
    """Check that the retained rounded receipt describes the displayed basket."""
    from .composition import _digest, _plan_id, _source

    receipt = plan.verification_receipt
    if not receipt:
        return
    if (receipt.get('status') not in ('verified', 'limited') or receipt.get('violations')
            or not isinstance(receipt.get('allocation'), dict)
            or plan.post_trade_allocation != {k: float(v) for k, v in receipt['allocation'].items()}
            or receipt.get('source_sha256') != _source(portfolio)
            or receipt.get('plan_sha256') != _plan_id(plan)
            or receipt.get('orders_sha256') != _digest([asdict(order) for order in orders])
            or receipt.get('receipt_sha256') != _digest({k: v for k, v in receipt.items()
                                                         if k != 'receipt_sha256'})):
        raise ValueError('Rounded basket verification is stale or invalid')
