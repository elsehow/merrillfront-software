"""One cash-first review using the household's adopted funding and allocation rules."""
import calendar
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
        result.append((start, end, row['kind'], dollars(row['amount'], row['currency'], fx, signed=True), once))
    return result


def check_in(snapshot, inputs, policy):
    """Summarize observed cash flows, forecast funding, then assess the opening allocation."""
    day = snapshot['as_of']
    fx = snapshot['fx']
    adjustments = changes(inputs.get('changes', []), fx)
    cpi = number(inputs.get('cpi') or 1)
    if cpi <= 0:
        raise ValueError('The CPI ratio must be positive.')
    def budget(period, fraction=D(1), after=None):
        income, spending = snapshot['budget'](period)
        amounts = {'income': income * cpi * fraction, 'spending': spending * cpi * fraction}
        for start, end, kind, delta, once in adjustments:
            if start <= period and (end is None or period <= end):
                if once is None:
                    amounts[kind] += delta * fraction
                elif after is None or once > after:
                    amounts[kind] += delta
        if min(amounts.values()) < 0:
            raise ValueError(f'Adjustments make the {month_key(period)} budget negative.')
        return amounts

    closed = last_closed(day)
    comparisons = []
    for label, count in [('YTD', closed.month if closed.year == day.year else 0), ('TTM', 12)]:
        periods = [month(closed, -i) for i in reversed(range(count))]
        if not periods:
            continue
        amounts = [budget(p) for p in periods]
        observed = inputs.get(label, {})
        for kind in ('income', 'spending'):
            raw = observed.get(kind)
            actual = None if raw in (None, '') else dollars(raw, observed[kind + '_currency'], fx)
            planned = sum(a[kind] for a in amounts)
            delta = None if actual is None else actual - planned
            comparisons.append(dict(period=label, start=month_key(periods[0]), end=month_key(closed),
                                    kind=kind, plan=planned, actual=actual, delta=delta,
                                    material=delta is not None and delta != 0 and
                                    abs(delta) >= planned * snapshot['material_fraction']))

    spending = policy['spending']
    # A dated, unposted payment at this check-in changes both cash and household
    # wealth. A subsequent bond-to-cash sale is an internal transfer.
    settling = sum((delta if kind == 'income' else -delta
                    for _, _, kind, delta, once in adjustments if once == day), ZERO)
    cash = snapshot['cash'] + settling
    post_total = snapshot['total'] + settling
    if post_total <= 0:
        raise ValueError('Today’s unposted expenses exhaust household assets. Review the funding inputs.')
    bonds = snapshot['funding_bonds']
    opening = spending(cash, bonds, cpi)
    floor = opening['household_cash_floor_usd']
    forecast = []
    lowest = cash
    tax_date = snapshot['tax_due']
    prepaid = number(inputs.get('instalments') or snapshot.get('tax_prepaid') or 0)
    tax_estimate = number(inputs.get('tax_estimate') or snapshot['tax_cad'])
    tax_due = max(ZERO, tax_estimate - prepaid) * fx
    # A forward cash budget. Pay a dated bill once, even in the partial opening month.
    # Current-month run rates and monthly changes are spread over calendar days.
    for i in range(13):
        period = month(day, i)
        days = calendar.monthrange(period.year, period.month)[1]
        fraction = D(days - day.day) / days if i == 0 else D(1)
        if not fraction:
            continue
        amounts = budget(period, fraction, day)
        inc, exp = amounts['income'], amounts['spending']
        payouts = snapshot['payout_per_month'] * cpi * fraction
        tax = tax_due if tax_date > day and month(tax_date) == period else ZERO
        other_receipts = sum((number(amount) for when, amount in snapshot.get('dated_receipts', ())
                              if day < when and month(when) == period), ZERO)
        cash += inc + payouts + other_receipts - exp - tax
        lowest = min(cash, lowest)
        forecast.append(dict(month=month_key(period), other_receipts=other_receipts, income=inc, spending=exp, payouts=payouts, tax=tax,
                             cash=cash, gap=max(ZERO, floor - cash)))
    sensitivity_gap = None
    if snapshot.get('tax_high_cad') is not None and not inputs.get('tax_estimate') and tax_date > day:
        extra_tax = max(ZERO, number(snapshot['tax_high_cad']) - prepaid) * fx - tax_due
        sensitivity_gap = max([ZERO] + [floor - row['cash'] + extra_tax for row in forecast
                                       if row['month'] >= month_key(tax_date)])
    funding = spending(lowest, bonds, cpi)
    first_gap = next((r['month'] for r in forecast if r['gap']), None)
    if opening['taxable_bond_sale_usd'] or opening['shortfall_for_taxable_lot_review_usd']:
        first_gap = month_key(day)

    # Scheduled allocation uses the balance after today's bills. If funding
    # requires equity sales the precise post-sale allocation is still unknown.
    ends = [month(day, 1-i) - timedelta(days=1) for i in range(13)]
    due = next((d for d in ends if snapshot['policy_start'] <= d <= day and
                d.month in snapshot['review_months']), None)
    scheduled = due is not None and str(due) > inputs.get('last_reviewed', '')
    allocation = {'action': 'no_scheduled_review'}
    early = bool(inputs.get('early'))
    stale = snapshot['stale']
    timing = None
    breach = False
    if 'equity_band' in snapshot and day >= snapshot['policy_start']:
        lower, upper = map(number, snapshot['equity_band'])
        weight = snapshot['equity'] / post_total
        breach = weight < lower or weight > upper
        timing = dict(weight=weight, lower=lower, upper=upper, outside_band=breach)
        if 'equity_target' in snapshot:
            timing.update(target=number(snapshot['equity_target']),
                          drift_percentage_points=100 * (weight - number(snapshot['equity_target'])))
    # Some adapters can show a dated comparison while explicitly blocking selection.
    drift_review = breach and not stale
    if (scheduled or early or drift_review) and (not stale or policy.get('dated_allocation_preview')):
        if (opening['shortfall_for_taxable_lot_review_usd'] or
                policy.get('dated_allocation_preview') and opening['taxable_bond_sale_usd']):
            allocation = {'action': 'reconcile_funding_first'}
        else:
            allocation = policy['allocation'](day, snapshot['equity'], post_total, early or scheduled or drift_review)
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
    material = any(r['material'] for r in comparisons)
    unresolved = material and not inputs.get('explained')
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
        study_month = month(date.fromisoformat(lifetime['as_of']))
        next_review = month(study_month, 12)
        recurring = any(once is None and delta and (end is None or end >= month(day))
                        for start, end, kind, delta, once in adjustments)
        reference = lifetime.get('balance_reference_real')
        balance_alert = (reference is not None and not stale and
                         post_total < reference * cpi * (1 - lifetime['balance_alert_fraction']))
        if balance_alert:
            status = 'Update the lifetime study because portfolio assets fell materially below the cash-flow-adjusted baseline.'
        elif month(day) >= next_review or recurring or inputs.get('life_change'):
            status = 'Update the lifetime study using current balances and assumptions.'
        elif unresolved or first_gap:
            status = 'Check whether the spending or cash difference changes the lifetime budget.'
        else:
            status = 'Use the dated study as the planning baseline.'
        lifetime.update(status=status, next_review=month_key(next_review))
    return dict(verdict=verdict, lifetime=lifetime, sensitivity_gap=sensitivity_gap, comparisons=comparisons, missing=missing, unresolved=unresolved,
                opening=opening, funding=funding, first_gap=first_gap, forecast=forecast,
                equity_weight=snapshot['equity'] / snapshot['total'], floor=floor, settling=settling,
                post_cash=snapshot['cash'] + settling, post_total=post_total,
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
