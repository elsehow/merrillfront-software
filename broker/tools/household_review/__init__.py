"""One cash-first review using the household's adopted funding and allocation rules."""
import csv
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
from datetime import date, timedelta
from decimal import Decimal, InvalidOperation

D = Decimal
ZERO = D(0)


def month(day, offset=0):
    index = day.year * 12 + day.month - 1 + offset
    return date(index // 12, index % 12 + 1, 1)


def month_key(day):
    return day.strftime('%Y-%m')


def last_closed(day):
    tomorrow = day + timedelta(days=1)
    return month(tomorrow, -1)


def number(value, *, signed=False):
    try:
        result = D(str(value))
    except InvalidOperation as error:
        raise ValueError('Enter a numeric amount.') from error
    if not result.is_finite() or abs(result) > 10**12 or (not signed and result < 0):
        raise ValueError('Amount outside the supported range.')
    return result


def dollars(value, currency, fx, *, signed=False):
    if currency not in ('USD', 'CAD'):
        raise ValueError('Choose CAD or USD.')
    return number(value, signed=signed) * (fx if currency == 'CAD' else 1)


def changes(rows, fx):
    result = []
    for row in rows:
        if not any(row.get(k) for k in ('amount', 'start', 'end', 'note', 'once')):
            continue
        once = date.fromisoformat(row['once']) if row.get('once') else None
        if once and (row.get('start') or row.get('end')):
            raise ValueError('Choose either a one-time date or a recurring start month.')
        start = month(once) if once else date.fromisoformat(row['start'] + '-01')
        end = date.fromisoformat(row['end'] + '-01') if row.get('end') else None
        if once:
            end = start
        if end and start > end:
            raise ValueError('A change ends before its start month.')
        if row['kind'] not in ('income', 'spending') or not row['note'].strip():
            raise ValueError('Give each change a description and select income or spending.')
        result.append(dict(start=str(start), end=str(end) if end else None, once=str(once) if once else None,
                           kind=row['kind'], amount=dollars(row['amount'], row['currency'], fx, signed=True)))
    return result


def _report(snapshot, inputs, cpi, floor, dated):
    # Source checkout and installed release use different package roots.
    if __package__ == 'tools.household_review':
        from src.planner.optimizer.native import invoke
    else:
        from planner.optimizer.native import invoke

    day = snapshot['as_of']
    fx = snapshot['fx']
    closed = last_closed(day)
    def observed(label):
        row = inputs.get(label, {})
        return [None if row.get(k) in (None, '') else dollars(row[k], row[k + '_currency'], fx)
                for k in ('income', 'spending')]

    # Ask the dated budget provider only for months in the two windows.
    first = month(closed, -11)
    count = 24 if closed == month(day) else 25
    periods = [month(first, i) for i in range(count)]
    study = snapshot.get('lifetime')
    return invoke('review', dict(
        kind='check_in', day=str(day), floor=floor, cpi=cpi, fx=fx,
        cash=snapshot['cash'], total=snapshot['total'], equity=snapshot['equity'],
        budgets={str(period): snapshot['budget'](period) for period in periods},
        changes=changes(inputs.get('changes', []), fx),
        ytd=observed('YTD') if closed.year == day.year else [None, None], ttm=observed('TTM'),
        material_fraction=snapshot['material_fraction'], payout=snapshot['payout_per_month'],
        receipts=[(str(when), number(amount)) for when, amount in snapshot.get('dated_receipts', ())],
        tax_due=str(snapshot['tax_due']), tax_cad=number(inputs.get('tax_estimate') or snapshot['tax_cad']),
        prepaid=number(inputs.get('instalments') or snapshot.get('tax_prepaid') or 0),
        high_cad=None if inputs.get('tax_estimate') else snapshot.get('tax_high_cad'),
        review_months=snapshot['review_months'], policy_start=str(snapshot['policy_start']),
        last_reviewed=inputs.get('last_reviewed') or None, band=snapshot.get('equity_band'),
        target=snapshot.get('equity_target'), stale=snapshot['stale'], early=bool(inputs.get('early')),
        explained=bool(inputs.get('explained')), life_change=bool(inputs.get('life_change')),
        dated_preview=dated, lifetime=None if study is None else dict(
            as_of=study['as_of'], reference=study.get('balance_reference_real'),
            alert_fraction=study.get('balance_alert_fraction'))))


def _amounts(row, fields):
    return {k: D(row[k]) if row[k] is not None else None for k in fields.split() if k in row}


def check_in(snapshot, inputs, policy):
    """Apply policy callbacks to a single native forecast, keeping report field order."""
    day = snapshot['as_of']
    cpi = number(inputs.get('cpi') or 1)
    if cpi <= 0:
        raise ValueError('The CPI ratio must be positive.')
    spending = policy['spending']
    bonds = snapshot['funding_bonds']
    opening = spending(snapshot['cash'], bonds, cpi)
    floor = opening['household_cash_floor_usd']
    dated = bool(policy.get('dated_allocation_preview'))
    result = _report(snapshot, inputs, cpi, floor, dated)
    settling = D(result['settling'])
    post_cash, post_total = D(result['post_cash']), D(result['post_total'])
    if settling:
        opening = spending(post_cash, bonds, cpi)
    funding = spending(D(result['lowest']), bonds, cpi)
    first_gap = result['first_gap']
    sensitivity_gap = result['sensitivity_gap']
    if sensitivity_gap is not None:
        sensitivity_gap = D(sensitivity_gap)
    forecast = [dict(month=r['month'], **_amounts(r, 'other_receipts income spending payouts tax cash gap'))
                for r in result['forecast']]
    comparisons = [dict(period=r['period'], start=r['start'], end=r['end'], kind=r['kind'],
                        **_amounts(r, 'plan actual delta'), material=r['material']) for r in result['comparisons']]
    due = date.fromisoformat(result['due']) if result['due'] else None
    scheduled, early, stale = result['scheduled'], bool(inputs.get('early')), snapshot['stale']
    timing = result['allocation_timing']
    if timing is not None:
        timing = dict(**_amounts(timing, 'weight lower upper'), outside_band=timing['outside_band'],
                      **_amounts(timing, 'target drift_percentage_points'))
    allocation = {'action': 'no_scheduled_review'}
    if result['review']:
        if opening['shortfall_for_taxable_lot_review_usd'] or (dated and opening['taxable_bond_sale_usd']):
            allocation = {'action': 'reconcile_funding_first'}
        else:
            allocation = policy['allocation'](day, snapshot['equity'], post_total, True)
    if timing is not None:
        if stale:
            timing['message'] = 'Refresh balances to assess whether a rebalance is due.'
        elif (opening['shortfall_for_taxable_lot_review_usd'] or opening['taxable_bond_sale_usd']
              or allocation['action'] == 'reconcile_funding_first'):
            timing['message'] = 'Reconcile cash funding before deciding on allocation trades.'
        elif allocation['action'] == 'no_scheduled_review' or allocation['action'] == 'hold':
            timing['message'] = 'Hold and check the allocation again at the next review.'
        else:
            timing['message'] = allocation.get('verdict') or 'Review the allocation now.'
    observed_kinds = {row['kind'] for row in comparisons if row['actual'] is not None}
    missing = observed_kinds != {'income', 'spending'}
    unresolved = result['unresolved']
    withdrawal = policy['withdrawal'](day, inputs)
    if stale:
        verdict = 'Update the account balances'
    elif opening['shortfall_for_taxable_lot_review_usd']:
        verdict = 'Review taxable lots for the remaining cash need'
    elif opening['taxable_bond_sale_usd']:
        verdict = 'Raise cash from taxable short-term bonds'
    elif allocation.get('verdict'):
        verdict = allocation['verdict']
    elif allocation.get('internal_exchanges'):
        verdict = 'Rebalance inside the sheltered account'
    elif withdrawal['action'] != 'skip_distribution':
        verdict = 'Review the conditional retirement withdrawal'
    elif sensitivity_gap and not first_gap:
        verdict = 'Cash funding depends on the outstanding tax estimate'
    elif missing:
        verdict = ('Add household take-home earnings' if observed_kinds == {'spending'} else
                   'Add household spending' if observed_kinds == {'income'} else
                   'Add your actual spending and earnings')
    elif unresolved:
        verdict = 'Reconcile the difference from plan'
    elif first_gap:
        verdict = 'Plan for a cash shortfall'
    elif allocation.get('unfilled_usd'):
        verdict = 'Carry the remaining allocation drift to review'
    else:
        verdict = 'On track for this cash forecast. No trades.'
    lifetime = None
    if 'lifetime' in snapshot:
        lifetime = dict(snapshot['lifetime'])
        lifetime.update(status=result['lifetime']['status'], next_review=result['lifetime']['next_review'])
    return dict(verdict=verdict, lifetime=lifetime, sensitivity_gap=sensitivity_gap, comparisons=comparisons, missing=missing, unresolved=unresolved,
                opening=opening, funding=funding, first_gap=first_gap, forecast=forecast,
                equity_weight=D(result['equity_weight']), floor=floor, settling=settling,
                post_cash=post_cash, post_total=post_total,
                allocation=allocation, allocation_timing=timing, withdrawal=withdrawal, scheduled=scheduled, due=due, early=early)


def current_inputs(store, snapshot):
    """Load saved inputs, keeping only choices valid for this snapshot."""
    path = store / 'current.json'
    raw = path.read_bytes() if path.exists() else b''
    data = json.loads(raw) if raw else {}
    closed = month_key(last_closed(snapshot['as_of']))
    if data.get('closed') != closed:
        for k in ('YTD', 'TTM', 'explained', 'cash_sheet_receipt'):
            data.pop(k, None)
    if data.get('as_of') != snapshot['as_of'].isoformat():
        for k in ('early','bonds_first','credits','future_rate','no_prior_draw'):
            data.pop(k, None)
    data.update(as_of=snapshot['as_of'].isoformat(), closed=closed)
    if not data.get('instalments') and snapshot.get('tax_prepaid') is not None:
        data['instalments'] = str(snapshot['tax_prepaid'])
    return data, hashlib.sha256(raw).hexdigest()


def save_inputs(store, snapshot, values, revision, *, complete_with=None):
    """Save atomically, optionally closing the review under the supplied policy."""
    if complete_with is not None:
        report = check_in(snapshot, values, complete_with)
        if not report['scheduled'] or snapshot['stale']:
            raise ValueError('A due allocation review needs current balances before it can be marked reviewed.')
        allocation = report['allocation']
        if (allocation['action'] == 'reconcile_funding_first' or
                allocation['action'] == 'household_comparison' and not allocation.get('selected')):
            raise ValueError('Finish the household allocation comparison before marking it reviewed.')
        values = {**values, 'last_reviewed': str(report['due'])}
    store.mkdir(mode=0o700, parents=True, exist_ok=True)
    with (store/'write.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if current_inputs(store, snapshot)[1] != revision:
            raise ValueError('Another check-in was saved. Reload before saving these edits.')
        text = json.dumps(values, sort_keys=True, indent=2) + '\n'
        with tempfile.NamedTemporaryFile(dir=store, mode='w', delete=False) as out:
            out.write(text)
            name = out.name
        try:
            os.replace(name, store/'current.json')
        finally:
            Path(name).unlink(missing_ok=True)


def monthly_totals(upload, snapshot):
    """Only complete calendar months enter either aggregate. Zero is a reported amount."""
    reader = csv.DictReader(io.StringIO(upload.read().decode('utf-8-sig')))
    required = {'month','currency','net_income','spending'}
    if not required <= set(reader.fieldnames or ()) or set(reader.fieldnames) - required - {'usd_per_unit'}:
        raise ValueError('CSV columns must be month,currency,net_income,spending with optional usd_per_unit.')
    rows = {}
    seen = set()
    for r in reader:
        day = date.fromisoformat(r['month']+'-01')
        currency = r['currency']
        if (day,currency) in seen or day > last_closed(snapshot['as_of']):
            raise ValueError('Use unique, completed month and currency pairs.')
        seen.add((day,currency))
        fx = snapshot['fx']
        if r.get('usd_per_unit'):
            fx = number(r['usd_per_unit'])
            if fx <= 0 or (currency == 'USD' and fx != 1):
                raise ValueError('Invalid monthly FX rate.')
        totals = rows.setdefault(day, dict(income=0,spending=0))
        for kind,key in [('income','net_income'),('spending','spending')]:
            totals[kind] += dollars(r[key],currency,fx)
    end = last_closed(snapshot['as_of'])
    result = {}
    for period, count in [('YTD', end.month if end.year==snapshot['as_of'].year else 0),('TTM',12)]:
        months = [month(end,-i) for i in range(count)]
        if count and all(m in rows for m in months):
            result[period] = {kind: str(sum(rows[m][kind] for m in months)) for kind in ('income','spending')}
            result[period].update(income_currency='USD',spending_currency='USD')
    if not result:
        raise ValueError('CSV coverage is incomplete for both review windows. Enter period totals or provide the missing months.')
    return result
