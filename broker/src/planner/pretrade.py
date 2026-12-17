"""Offline transport to the one native pretrade executor; no accounting rules."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from .runtime import location, mode


def assess(request, plan, accounting):
    """Check explicit invented opening instructions, preserving native refusals."""
    if mode() != 'demo':
        raise ValueError('Offline pretrade review requires explicit demo mode')
    return _native(request, plan, accounting)


def _payload(request):
    return json.dumps(request, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def _native(request, plan, accounting):
    if not isinstance(request, dict) or not isinstance(request.get('candidates'), list):
        raise ValueError('Pretrade requires an explicit opening request')
    payload = _payload(request)
    plan, accounting = Path(plan).resolve(), Path(accounting).resolve()
    evidence = accounting.read_bytes()
    binary = location('MERRILLFRONT_BIN_DIR') / 'finplan'
    revision = hashlib.sha256(binary.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory(prefix='broker-pretrade-') as temporary:
        trades = Path(temporary) / 'trades.json'
        trades.write_bytes(payload)
        command = [str(binary), 'pretrade', '--plan', str(plan),
                   '--opening-trades', str(trades), '--opening-accounting', str(accounting)]
        if os.environ.get('MERRILLFRONT_DESCENDANT_TEMPLATE'):
            command.extend(['--lifecycle-template', str(location('MERRILLFRONT_DESCENDANT_TEMPLATE'))])
        try:
            run = subprocess.run(command,
                cwd=temporary, text=True, capture_output=True, timeout=60, check=False)
        except (OSError, subprocess.SubprocessError) as error:
            raise ValueError('Native pretrade assessment is unavailable; no fallback is permitted') from error
        try:
            result = json.loads(run.stdout)
        except ValueError as error:
            detail = run.stderr.strip()[:1000] or 'missing or incompatible native receipt'
            raise ValueError(f'Native pretrade did not admit the supplied inputs: {detail}') from error
    if (not isinstance(result, dict) or result.get('schema_version') != 1
            or result.get('kind') != 'offline_pretrade' or result.get('scope') != 'opening_execution_only'
            or result.get('execution_authority') is not False
            or result.get('recommendation_eligible') is not False or result.get('worlds_generated') != 0
            or result.get('tax_coverage_status') != 'not_certified'
            or result.get('binary_sha256') != revision
            or result.get('request_sha256') != hashlib.sha256(payload).hexdigest()
            or result.get('opening_accounting_sha256') != hashlib.sha256(evidence).hexdigest()
            or hashlib.sha256(binary.read_bytes()).hexdigest() != revision
            or accounting.read_bytes() != evidence):
        raise ValueError('Native pretrade receipt differs from the explicit reviewed inputs')
    rows = result.get('candidates')
    expected = ['hold', *[candidate['id'] for candidate in request['candidates']]]
    if (not isinstance(rows, list) or any(not isinstance(row, dict) for row in rows)
            or [row.get('id') for row in rows] != expected
            or any(row.get('status') not in ('accepted', 'refused') for row in rows)
            or type(result.get('all_execution_feasible')) is not bool
            or result['all_execution_feasible'] != all(row['status'] == 'accepted' for row in rows)
            or run.returncode != (0 if result['all_execution_feasible'] else 1)):
        raise ValueError('Native pretrade receipt has inconsistent candidate execution results')
    for row in rows:
        if row['status'] == 'accepted':
            audit = row.get('audit')
            if (not isinstance(audit, dict) or not isinstance(audit.get('opening'), dict)
                    or not isinstance(audit.get('proved_books'), dict)
                    or not isinstance(audit.get('positions_after_replacement_matching'), list)
                    or not isinstance(audit.get('replacement_review'), dict)
                    or audit['replacement_review'].get('tax_coverage_status') != 'not_certified'
                    or audit['replacement_review'].get('final_deductibility_certified') is not False):
                raise ValueError('Native pretrade omitted execution or unresolved tax-coverage evidence')
        elif not isinstance(row.get('error'), str) or not row['error']:
            raise ValueError('Native pretrade omitted its execution refusal reason')
    for row, candidate in zip(rows[1:], request['candidates'], strict=True):
        if row.get('candidate') != {'cash_topup_usd': 0, **candidate}:
            raise ValueError('Native pretrade executed different candidate instructions')
    return result


def assess_export(portfolio, cfg, model, plan, orders, sells, include_buys, review, accounting):
    """Check each executable stage against opening cash and custody independently."""
    from dataclasses import replace
    from decimal import Decimal
    from .household_scoring import make_request
    from .optimizer.costs import estimate_costs

    if accounting is None:
        raise ValueError('Supply --pretrade-accounting with the dated opening evidence.')
    if cfg.facts is None or any(lot.holding_period_date is None for lot in portfolio.lots):
        raise ValueError('Account and holding-period evidence are required.')
    if len(plan.buys) != len(orders) or any(
        (b.symbol, b.quantity, b.dollars) != (o.symbol, o.shares, float(o.price * o.shares))
        or o.dollars != o.limit_price * o.shares or o.limit_price <= 0
        for b, o in zip(plan.buys, orders)
    ):
        raise ValueError('Buy orders differ from the finalized plan.')
    quantities = {}
    for sale in plan.sells:
        if (not 0 <= sale.lot_idx < len(portfolio.lots) or sale.quantity <= 0
                or portfolio.lots[sale.lot_idx].symbol != sale.symbol):
            raise ValueError('Each sale needs an explicit quantity and a matching source lot.')
        quantities[sale.symbol] = quantities.get(sale.symbol, Decimal(0)) + Decimal(str(sale.quantity))
    if quantities != {symbol: Decimal(str(row.quantity)) for symbol, row in sells.items()}:
        raise ValueError('Sell orders differ from the selected lot quantities.')

    # Price the sales at supplied marks. The purchases together must fit
    # at their limits without any proceeds from the sales. These staged
    # baskets differ from the verifier's original marked basket.
    stages = {}
    if sells:
        fees = float(estimate_costs(cfg, lots=[
            (s.market_value, s.quantity, 1) for s in sells.values()
        ])['total'])
        stages['sales'] = replace(plan, buys=(), transaction_cost=fees, verification_receipt={})
    if include_buys and orders:
        buys = tuple(replace(b, dollars=float(o.dollars)) for b, o in zip(plan.buys, orders))
        fees = float(estimate_costs(cfg, lots=[(o.dollars, o.shares, 1) for o in orders])['total'])
        stages['purchases'] = replace(plan, sells=(), buys=buys, transaction_cost=fees, verification_receipt={})
        if sells:
            # Retain same-day replacement effects as well as each isolated stage.
            stages['combined'] = replace(plan, buys=buys, transaction_cost=fees + stages['sales'].transaction_cost,
                                         verification_receipt={})
    if not stages:
        raise ValueError('No executable orders remain after the settled cash check.')
    revision = hashlib.sha256(json.dumps(review, sort_keys=True, default=str).encode()).hexdigest()
    request = make_request(portfolio, model, stages, cfg.facts.account,
                           str(portfolio.price_as_of)[:10], revision)
    receipt = _native(request, cfg.facts.plan_path, accounting)
    if not receipt['all_execution_feasible']:
        raise ValueError(' '.join(f"{row['id']} refused. {row['error']}" for row in receipt['candidates']
                                  if row['status'] == 'refused'))
    return _payload(request), receipt
