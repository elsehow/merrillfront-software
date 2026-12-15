"""Reviewable, revision-bound trade instructions; no inferred lot methods."""
from dataclasses import asdict
from collections import Counter
from datetime import date
from decimal import Decimal
import hashlib
import json

from . import clock


def review_plan(plan, portfolio, buy_orders):
    def identity(lot):
        return (lot.symbol, lot.lot_id, lot.open_date, lot.holding_period_date,
                lot.quantity, lot.cost_basis)
    identities = Counter(identity(lot) for lot in portfolio.lots)
    references = Counter((lot.symbol, lot.lot_id) for lot in portfolio.lots)
    lots = []
    for sell in plan.sells:
        lot = portfolio.lots[sell.lot_idx]
        origin = getattr(lot, 'originating_reference', False)
        lots.append({'symbol': sell.symbol, 'source_row': sell.lot_idx,
                     'broker_lot_id': None if origin else lot.lot_id,
                     'originating_reference': lot.lot_id if origin else None,
                     'matching_reference': ('broker_lot_id' if not origin and lot.lot_id and references[lot.symbol, lot.lot_id] == 1 else
                                            'origin_date_quantity_basis' if origin and identities[identity(lot)] == 1 else
                                            'acquisition_date_quantity_basis' if identities[identity(lot)] == 1 else 'ambiguous'),
                     'acquired': lot.open_date.isoformat(),
                     'holding_period_start': lot.holding_period_date.isoformat() if lot.holding_period_date else lot.open_date.isoformat(),
                     'quantity': str(sell.quantity), 'source_quantity': str(lot.quantity),
                     'source_us_basis': str(lot.cost_basis),
                     'source_us_basis_per_share': str(lot.cost_basis / lot.quantity),
                     'sold_us_basis': str(lot.cost_basis * Decimal(str(sell.quantity)) / lot.quantity),
                     'estimated_us_gain': sell.pnl})
    blockers = []
    if plan.verification_receipt:
        from .optimizer.verify import check_receipt_binding
        try:
            check_receipt_binding(plan, portfolio, buy_orders)
        except ValueError as error:
            blockers.append(str(error))
    if plan.composition_review:
        if plan.composition_review.get('packet', {}).get('analysis_only'):
            blockers.append('Conditional composition analysis cannot be exported as orders; generate a verified plan from reviewed account inputs.')
        from .optimizer.composition import validate_review
        try:
            validate_review(plan, portfolio, buy_orders)
        except ValueError as error:
            blockers.append(str(error))
    from .optimizer.types import search_passed
    if not search_passed(plan.solver_status, getattr(plan, "diagnostics", None)):
        blockers.append(f'Optimizer did not produce an optimal plan: {plan.solver_status}')
    if plan.household_recommendation_id:
        blockers.append('Use the reviewed rebalance for order export. This publication is a household study.')
    if not plan.source_revision:
        blockers.append('Source revision is unavailable.')
    if portfolio.export_date is None or not 0 <= (date.today() - portfolio.export_date).days <= 3:
        blockers.append('Import a current positions and YTD export pair (at most three calendar days old).')
    try:
        quoted = date.fromisoformat(str(portfolio.price_as_of)[:10])
        if not 0 <= (date.today() - quoted).days <= 3:
            blockers.append('Quotes are older than three calendar days; refresh prices.')
    except ValueError:
        blockers.append('Quote dates are missing; refresh all prices.')
    for order in buy_orders:
        try:
            when = date.fromisoformat(str(order.quote_as_of)[:10])
            if not 0 <= (date.today() - when).days <= 3:
                blockers.append(f'{order.symbol}: buy quote is stale; refresh it.')
        except ValueError:
            blockers.append(f'{order.symbol}: buy quote date is unavailable; refresh it.')
    if clock.today() != date.today():
        blockers.append('A hypothetical date can be reviewed but cannot be exported as orders.')
    if not plan.tax_scenarios:
        blockers.append('Canadian and US plan assessment is unavailable.')
    # Missing currency/holding-period fields can materially change tax cost.
    blockers += [w for w in portfolio.data_warnings if not w.startswith('US ')]
    full_symbols = {symbol for symbol in {s.symbol for s in plan.sells}
                    if abs(sum(s.quantity for s in plan.sells if s.symbol == symbol)
                           - sum(float(l.quantity) for l in portfolio.lots if l.symbol == symbol)) < 1e-7}
    for row in lots:
        if row['symbol'] not in full_symbols:
            if Decimal(row['quantity']) % 1:
                blockers.append(f"{row['symbol']}: partial fractional specific-lot matching is unsupported; revise the trade before order export.")
            if row['matching_reference'] == 'ambiguous':
                blockers.append(f"{row['symbol']}: selected lot is ambiguous by date, quantity and basis; provide broker lot details or OriginatingTransactionID before a partial sale.")
    instructions = [
        'Use the exact lots in specific-lots.csv. A symbol-level basket does not transmit tax-lot selection.',
        'An originating reference may cover several lots. Without a broker lot ID, also match acquisition date, source quantity and adjusted cost. Stop if the broker lot details do not match.',
        'In IBKR Tax Optimizer, match the listed lots before the broker deadline; reconcile filled shares, prices, fees and lot allocations with this review.',
        'Check purchases and DRIPs across both spouses, affiliated accounts and retirement accounts during the US wash-sale and Canadian superficial-loss windows. Account-only history cannot certify the household.',
        'Review provisional Canadian basis and YTD ranges and the before-credit US/Canadian tax estimates with the shared household plan.',
        'Submit buys only against available settled USD. After sales or FX conversions, import reconciled exports and generate a new plan; the old preview does not prove available cash.',
        'Confirm dated spending needs, their currencies, reserves and target allocations in the shared household plan before choosing trades.',
    ]
    # Display aggregation stays offline and reuses the retained native findings.
    # Legacy review must not acquire a new solver/binary dependency merely to
    # wrap existing validation messages in the common warning shape.
    from copy import deepcopy
    diagnostics = deepcopy(plan.composition_review.get('warning_assessment'))
    if diagnostics is None:
        domains = ['composition', 'source_freshness', 'identity_evidence',
                   'total_error_bound', 'tax_completeness', 'execution_and_settlement']
        diagnostics = dict(schema_version=1, warnings=[dict(code='assessment_incomplete',
            severity='caution', scope='report', message='No native composition warning assessment is attached.',
            next_action='Run composition readiness when company matching is required.',
            evidence=dict(domains=','.join(domains)))], unassessed_domains=domains,
            execution_authority=False)
    for code, severity, scope, messages in (
        ('rounded_basket_coverage', 'caution', 'proposal', plan.verification_receipt.get('unsupported', ())),
        ('external_planning_finding', 'caution', 'portfolio', portfolio.data_warnings + plan.planning_warnings),
        ('existing_gate_blocked', 'blocker', 'order_export', blockers),
    ):
        for message in dict.fromkeys(messages):
            warning = dict(code=code, severity=severity, scope=scope, message=message,
                next_action='Resolve the reported finding; existing validation gates still apply.',
                evidence=dict(message=message))
            if warning not in diagnostics['warnings']:
                diagnostics['warnings'].append(warning)
    payload = {'as_of': clock.today().isoformat(), 'source_revision': plan.source_revision,
               'household_recommendation_id': plan.household_recommendation_id,
               'positions_as_of': str(portfolio.export_date), 'quotes_as_of': portfolio.price_as_of,
               'specific_lots': lots, 'buys': [asdict(o) for o in buy_orders],
               'tax_scenarios': plan.tax_scenarios, 'review_instructions': instructions,
               'composition_review': plan.composition_review,
               'rounded_verification': {k: plan.verification_receipt[k] for k in ('status', 'receipt_sha256')
                                        if k in plan.verification_receipt},
               'warnings': list(dict.fromkeys(portfolio.data_warnings + plan.planning_warnings)),
               'structured_warnings': diagnostics['warnings'],
               'warning_assessment': diagnostics,
               'export_blockers': list(dict.fromkeys(blockers))}
    payload['plan_id'] = hashlib.sha256(json.dumps(payload, sort_keys=True, default=str).encode()).hexdigest()[:24]
    return payload


def available_usd(portfolio):
    if portfolio.cash.settled_balances:
        return max(Decimal(0), min(dict(portfolio.cash.settled_balances).get('USD', Decimal(0)),
                                  dict(portfolio.cash.balances).get('USD', Decimal(0))))
    # Missing settlement information cannot establish spendable USD.
    return Decimal(0)
