"""Broker-specific wire adapter to the native pretrade executor. No simulation or decision code."""


def make_request(portfolio, model, plans, account, as_of, revision):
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
        candidates.append(candidate)
    return dict(schema_version=2, account=account, as_of=as_of, source_revision=revision,
                cash_usd=float(portfolio.cash.usd_balance), cad_per_usd=model.fx, lots=lots, candidates=candidates)
