"""Private check-in form and read-only proposal preview. Never submits broker orders."""
import csv
from datetime import date
import fcntl
import hashlib
import io
import json
import os
import secrets
from pathlib import Path
import tempfile

from flask import Flask, abort, render_template, request, send_from_directory
from . import check_in, last_closed, month, month_key, dollars


def current_inputs(store, snapshot):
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


def save_inputs(store, snapshot, values, revision):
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
            from . import number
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


def create_app(provider, store, preview_dir, policy_comparison=None):
    app = Flask(__name__, template_folder=str(Path(__file__).with_name('templates')), static_folder=None)
    save_token = secrets.token_urlsafe(32)
    app.config['MAX_CONTENT_LENGTH'] = 512 * 1024
    app.jinja_env.filters['usd'] = lambda v: f'${v:,.0f}' if v >= 0 else f'−${-v:,.0f}'

    @app.after_request
    def private(response):
        response.headers['Cache-Control'] = 'no-store'
        return response

    @app.route('/', methods=['GET','POST'])
    def home():
        try:
            s, policy = provider()
            values, revision = current_inputs(store,s)
        except (ValueError, OSError, KeyError) as exc:
            return render_template('missing.html',error=str(exc)), 422
        error = message = ''
        report = None
        try:
            if request.method == 'POST':
                form = request.form
                if form.get('closed') != values['closed'] or form.get('as_of') != values['as_of']:
                    raise ValueError('The review date changed. Reload the page.')
                for label in ('YTD','TTM'):
                    values[label] = {k:form.get(label+'_'+k,'') for k in
                                     ('income','spending','income_currency','spending_currency')}
                for key in ('explained','early','life_change','bonds_first','no_prior_draw','credits'):
                    values[key] = key in form
                for key in ('instalments','tax_estimate','cpi','future_rate'):
                    values[key] = form.get(key,'')
                keys = ('note','kind','amount','currency','start','end','once')
                values['changes'] = [dict(zip(keys,row)) for row in zip(*(form.getlist(k) for k in keys),strict=True)
                                     if any(row[i] for i in (0,2,4,5,6))]
                upload = request.files.get('monthly')
                if upload and upload.filename:
                    raw = upload.read()
                    header = next(csv.reader(io.StringIO(raw.decode('utf-8-sig'))), [])
                    if 'cash_sheet' in s and 'net_income' not in header:
                        from .cash_sheet import parse_sheet
                        windows, values['cash_sheet_receipt'] = parse_sheet(raw, s)
                        for label, totals in windows.items():
                            values[label].update(totals)
                    else:
                        values.update(monthly_totals(io.BytesIO(raw),s))
                        values.pop('cash_sheet_receipt',None)
            report = check_in(s,values,policy)
            if request.method=='POST' and form.get('action')=='save':
                if not secrets.compare_digest(form.get('save_token', ''), save_token):
                    raise ValueError('Reload the private check-in before saving.')
                if form.get('complete'):
                    if not report['scheduled'] or s['stale']:
                        raise ValueError('A due allocation review needs current balances before it can be marked reviewed.')
                    values['last_reviewed'] = str(report['due'])
                save_inputs(store,s,values,form.get('revision'))
                _, revision = current_inputs(store,s)
                message = 'Check-in saved privately.'
        except (ValueError, KeyError, ArithmeticError) as exc:
            error = str(exc)
        return render_template('review.html',s=s,r=report,v=values,revision=revision,save_token=save_token,error=error,message=message,has_comparison=policy_comparison is not None), 422 if error else 200

    @app.get('/policies/')
    def policies():
        if policy_comparison is None:
            abort(404)
        try:
            result = policy_comparison(
                gamma=request.args.get('gamma') or None,
                bond=request.args.get('bond'),
                tax=request.args.get('tax', 'distributions'),
                spending=request.args.get('spending', 'adaptive'),
            )
        except (OSError, ValueError, KeyError) as exc:
            return render_template('policies.html', error=str(exc), r=None), 422
        return render_template('policies.html', r=result)

    @app.get('/rebalance/')
    def rebalance():
        return send_from_directory(preview_dir,'index.html')

    @app.get('/<path:name>')
    def preview(name):
        if name.startswith('rebalance/'):
            name = name[len('rebalance/'):]
        if name not in ('lots.html','data.json','index.html') and not name.startswith('assets/'):
            abort(404)
        return send_from_directory(preview_dir,name)
    return app
