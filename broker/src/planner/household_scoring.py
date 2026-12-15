"""Broker-specific wire adapter to Merrillfront. No simulation or decision code."""
from decimal import Decimal, InvalidOperation


def _verified_fees(portfolio, plan, orders):
    from .optimizer.verify import check_receipt_binding

    check_receipt_binding(plan, portfolio, orders)
    receipt = plan.verification_receipt
    cent = Decimal('.01')

    def amount(value):
        parsed = Decimal(str(value))
        if not parsed.is_finite() or parsed < 0:
            raise ValueError('Invalid verified fee amount')
        return parsed

    try:
        booked = receipt['booking']
        commissions = amount(booked['commissions_usd'])
        spread = amount(booked['spread_allowance_usd'])
        if abs(amount(booked['transaction_cost']) - amount(plan.transaction_cost)) > cent:
            raise ValueError('Verified transaction cost differs from the finalized plan')

        sale_fees = []
        for sale, row in zip(plan.sells, receipt['sells'], strict=True):
            source = portfolio.lots[sale.lot_idx]
            quantity = Decimal(str(sale.quantity)) if sale.quantity else source.quantity
            if (row['source_index'], row['source_lot_id'], row['symbol'], amount(row['quantity'])) != (
                sale.lot_idx, source.lot_id or None, sale.symbol, quantity
            ):
                raise ValueError('Verified sale differs from the finalized source lot')
            sale_fees.append(amount(row['commission_usd']))

        buy_fees = []
        for buy, order, row in zip(plan.buys, orders, receipt['purchases'], strict=True):
            if ((buy.symbol, buy.quantity, buy.dollars) != (order.symbol, order.shares, float(order.price * order.shares))
                    or (row['symbol'], row['quantity'], amount(row['mark_usd'])) != (order.symbol, order.shares, order.price)):
                raise ValueError('Verified purchase differs from the finalized order')
            buy_fees.append(amount(row['commission_usd']))

        if (sum(sale_fees + buy_fees) != commissions
                or any(fee % cent for fee in (*sale_fees, *buy_fees, spread))):
            raise ValueError('Verified fees do not reconcile to the booked commissions')
    except (KeyError, TypeError, InvalidOperation) as error:
        raise ValueError('Invalid rounded-basket fee booking') from error

    return float(commissions + spread), dict(
        sale_commissions_usd=[float(fee) for fee in sale_fees],
        buy_commissions_usd=[float(fee) for fee in buy_fees],
        spread_allowance_usd=float(spread),
    )


def make_request(portfolio, model, plans, account, as_of, revision, *, orders_by_plan=None):
    lots = [dict(symbol=lot.symbol, quantity=float(lot.quantity), value_usd=float(lot.market_value), basis_usd=float(lot.cost_basis),
                 basis_cad=float(lot.market_value)*model.fx-model.ca_gain_per_lot[i],
                 acquired=lot.holding_period_date.isoformat()) for i, lot in enumerate(portfolio.lots)]
    candidates = []
    for name, plan in plans.items():
        if any(type(b.quantity) is not int or b.quantity <= 0 for b in plan.buys):
            raise ValueError('Household comparison requires finalized buy share quantities')
        sales = []
        for sale in plan.sells:
            if not 0 <= sale.lot_idx < len(portfolio.lots):
                raise ValueError('Household comparison requires a valid source lot')
            lot = portfolio.lots[sale.lot_idx]
            fraction = sale.quantity/float(lot.quantity) if sale.quantity else 1.0
            if abs(sale.market_value-float(lot.market_value)*fraction) > 0.02:
                raise ValueError('Household comparison requires exact finalized trade marks')
            sales.append(dict(lot=sale.lot_idx, fraction=fraction))
        candidate = dict(id=name, sales=sales,
            buys=[dict(symbol=b.symbol, quantity=b.quantity, value_usd=b.dollars) for b in plan.buys], fees_usd=plan.transaction_cost)
        if getattr(plan, 'verification_receipt', None):
            if orders_by_plan is None or name not in orders_by_plan:
                raise ValueError('Verified household fees require the finalized orders')
            candidate['fees_usd'], candidate['fee_breakdown'] = _verified_fees(
                portfolio, plan, orders_by_plan[name])
        candidates.append(candidate)
    return dict(schema_version=2, account=account, as_of=as_of, source_revision=revision,
                cash_usd=float(portfolio.cash.usd_balance), cad_per_usd=model.fx, lots=lots, candidates=candidates)
