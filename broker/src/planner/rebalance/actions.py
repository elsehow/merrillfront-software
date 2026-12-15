"""The few steps that change state. Each is a dry run unless `write` is set.

A dry run reports what would be recorded. A write saves a new immutable record
(or delegates to the existing shared importer or composition store) and never
edits an earlier one. None of these steps exports or places orders.
"""
from __future__ import annotations

from dataclasses import asdict, replace
from decimal import Decimal
import json
from pathlib import Path
import subprocess

from . import records
from ..runtime import stated_mode
from .context import TAX_AWARE_OBJECTIVE
from .workspace import digest, plain

OPERATOR_FILE = Path(__file__).resolve().parents[3] / 'operator' / 'REBALANCE_AGENT.md'


def _outcome(write, **values):
    return dict(written=bool(write), **values)


# -- workspace ----------------------------------------------------------------
def init(root, write):
    from . import workspace
    root = Path(root).expanduser().resolve()
    if not write:
        return _outcome(False, workspace=str(root), would_create=[workspace.MANIFEST, 'AGENTS.md', 'CLAUDE.md'])
    return _outcome(True, workspace=str(root), created=[str(p) for p in workspace.create(root, OPERATOR_FILE)])


# -- 1 Portfolio ----------------------------------------------------------------
def portfolio_import(ctx, report, write):
    """Validate (and with `write`, activate) one Flex XML through the shared importer."""
    from ..runtime import executable, resources
    facts = ctx.cfg.facts
    if facts is None:
        raise ValueError('config.yaml has no `facts:` block selecting the household plan and account')
    command = [str(executable('MERRILLFRONT_PYTHON')), str(resources() / 'tools/facts/import_report.py'),
               str(Path(report).resolve()), '--plan', str(facts.plan_path), '--account', facts.account]
    try:
        done = subprocess.run(command + (['--write'] if write else []), text=True, capture_output=True, timeout=120)
    except (OSError, subprocess.SubprocessError) as error:
        raise ValueError(f'Report import could not run: {error}') from error
    if done.returncode:
        raise ValueError((done.stderr or done.stdout).strip() or 'Report import failed')
    return _outcome(write, report=json.loads(done.stdout))


# -- 2 Compositions -------------------------------------------------------------
def compositions_refresh(ctx, write):
    due = sorted(s for s, row in ctx.composition_status.items() if row['refresh_due'] and not row['pending'])
    if not write:
        return _outcome(False, due=due)
    if stated_mode() != 'private':
        raise ValueError('Network composition refresh requires the private runtime; import provider files instead')
    ctx._shared()
    from tools.facts import exposures
    return _outcome(True, results=ctx.store.refresh_due(ctx.as_of, exposures.download))


def compositions_import(ctx, symbol, file, write):
    raw = Path(file).read_bytes()
    if symbol not in ctx.store.catalog['sources']:
        raise ValueError(f'{symbol} is not registered in the composition catalog')
    if not write:
        # Parse with the store's own provider parser so the dry run shows what would be imported.
        from tools.facts import exposures
        fund = exposures.parse(ctx.store.catalog['sources'][symbol]['provider'], raw)
        return _outcome(False, symbol=symbol, holdings_as_of=fund['as_of'], stock_rows=len(fund['rows']),
                        published_weight=fund['published_weight'],
                        note='Acceptance or quarantine is decided when the import is written.')
    return _outcome(True, symbol=symbol, result=ctx.store.ingest(symbol, raw, ctx.as_of))


def compositions_accept(ctx, symbol, snapshot, reason, write):
    row = ctx.composition_status.get(symbol)
    if row is None or row['pending'] != snapshot:
        raise ValueError('Name the exact pending snapshot shown by `check compositions`')
    if not reason or not reason.strip():
        raise ValueError('Record the reason for accepting this change')
    if write:
        ctx.store.accept(symbol, snapshot, ctx.as_of, reason)
    return _outcome(write, symbol=symbol, snapshot=snapshot, reason=reason)


def direct_rows_from_report(positions, held, registered):
    """Identifier rows for held securities the broker does not label as funds and
    the catalog does not register. Only the report's own identifiers are used."""
    rows = []
    for row in sorted(positions, key=lambda r: r['symbol']):
        if row['symbol'] not in held or row['symbol'] in registered or row.get('subCategory') == 'ETF':
            continue
        entry = dict(ticker=row['symbol'], name=row['description'])
        for key, source in (('cusip', 'cusip'), ('isin', 'isin'), ('country', 'issuerCountryCode')):
            if row.get(source):
                entry[key] = row[source]
        rows.append(entry)
    return rows


def direct_generate(ctx, write):
    """Write the direct-securities file from the verified Flex bundle's metadata."""
    from ..runtime import executable, resources
    positions, _ = ctx.export_pair
    manifest = positions.with_name(positions.name.replace('.positions.csv', '.activity.json'))
    if not manifest.is_file():
        raise ValueError('The selected report has no verified Flex bundle; import the Flex XML first')
    script = ('import json, sys; from pathlib import Path; sys.path.insert(0, sys.argv[1]); '
              'from flex import security_positions; print(json.dumps(security_positions(Path(sys.argv[2]))[1]))')
    try:
        done = subprocess.run([str(executable('MERRILLFRONT_PYTHON')), '-c', script,
                               str(resources() / 'tools/facts'), str(manifest)],
                              text=True, capture_output=True, timeout=60)
    except (OSError, subprocess.SubprocessError) as error:
        raise ValueError(f'The report metadata could not be read: {error}') from error
    if done.returncode:
        raise ValueError('The report lacks security metadata (conid, description, subCategory, listingExchange '
                         'and identifiers); add them to the Flex query: ' + done.stderr.strip().splitlines()[-1])
    try:
        registered = set(ctx.store.catalog['sources'])
    except (ValueError, OSError, KeyError):
        registered = set()
    rows = direct_rows_from_report(json.loads(done.stdout), set(ctx.held_symbols), registered)
    without = [r['ticker'] for r in rows if not r.get('cusip')]
    path = ctx.workspace.location('direct_securities') or ctx.workspace.root / 'direct-securities.json'
    if write:
        from .workspace import _write_atomically
        _write_atomically(path, json.dumps(rows, indent=2) + '\n')
        ctx.workspace.set_location('direct_securities', path)
    return _outcome(write, path=str(path), securities=rows, without_cusip=without)


# -- 3 Pinned bundle ------------------------------------------------------------
def bundle_freeze(ctx, write):
    required = ctx.required_funds
    if ctx.mandate is None:
        raise ValueError('Confirm the mandate first: the bundle must contain the chosen benchmark')
    if not required:
        raise ValueError('No fund compositions are required by this portfolio and mandate')
    unready = {s: (ctx.composition_status.get(s) or dict(warnings=['not registered']))['warnings']
               for s in required if not (ctx.composition_status.get(s) or {}).get('ready')}
    if unready:
        raise ValueError('Compositions are not ready to freeze: ' + json.dumps(unready, sort_keys=True))
    if not write:
        return _outcome(False, funds={s: dict(holdings_as_of=ctx.composition_status[s]['as_of'],
                                              checked_on=ctx.composition_status[s]['checked_on'])
                                      for s in required})
    bundle = ctx.store.freeze(required, ctx.as_of)
    record = ctx.workspace.put('bundle', dict(bundle=bundle))
    return _outcome(True, funds=required, bundle_id=bundle['content_sha256'], record=record['content_sha256'])


# -- 5 Target / mandate -----------------------------------------------------------
def mandate_confirm(ctx, write, **values):
    record = records.mandate(confirmed_on=ctx.as_of, **values)
    if write:
        record = ctx.workspace.put('mandate', record)
    return _outcome(write, mandate=record)


# -- 6 Tax configuration ----------------------------------------------------------
def tax_set(ctx, write, **changes):
    """Write this application's tax_profile.yaml, proving first that the planner loads it."""
    import tempfile
    import yaml
    from ..tax import load_tax_profile
    from ..tax_engine import load_tax_profile as engine_profile
    facts = ctx.cfg.facts
    if facts is None:
        raise ValueError('config.yaml has no `facts:` block; tax facts come from the household plan')
    path = ctx.config_dir / 'tax_profile.yaml'
    current = (yaml.safe_load(path.read_text()) or {}) if path.exists() else {}
    proposed = records.tax_profile(current, **changes)
    text = yaml.safe_dump(proposed, sort_keys=True)
    with tempfile.TemporaryDirectory(prefix='tax-profile-') as temporary:
        candidate = Path(temporary) / 'tax_profile.yaml'
        candidate.write_text(text)
        load_tax_profile(candidate, facts)
        engine_profile(candidate, facts)
    changed = {k: dict(before=current.get(k), after=proposed.get(k))
               for k in sorted(set(current) | set(proposed)) if current.get(k) != proposed.get(k)}
    if write and changed:
        from .workspace import _write_atomically
        _write_atomically(path, text)
    return _outcome(write and bool(changed), path=str(path), tax_profile=proposed, changed=changed)


def tax_confirm(ctx, confirmed_by, note, write):
    ctx.base_inputs  # refuse to record a configuration the joint tax model cannot load
    record = records.confirmation(subject='tax', fingerprint=digest(ctx.effective_tax),
                                  confirmed_by=confirmed_by, confirmed_on=ctx.as_of, note=note)
    if write:
        record = ctx.workspace.put('tax', record)
    return _outcome(write, confirmation=record, configuration=ctx.effective_tax)


# -- 7 Market snapshot ------------------------------------------------------------
def quotes_freeze(ctx, source_file, write):
    """Pin explicit dated buy quotes. Without a file, read the planner's existing
    price source (invented observations in demo mode, the live feed otherwise)."""
    symbols = ctx.buyable_symbols
    if source_file is not None:
        rows, source = json.loads(Path(source_file).read_text()), 'file:' + Path(source_file).name
        if not isinstance(rows, dict):
            raise ValueError('The quote file must map each symbol to {"price": ..., "as_of": ...}')
    else:
        from ..prices import _price_cache, fetch_prices
        fetched = fetch_prices(symbols)
        cached, _ = _price_cache.load()
        rows = {s: [str(fetched[s]), row[1] if isinstance(row, list) and len(row) > 1 else None]
                for s in fetched for row in [cached.get(s)]}
        source = 'planner_price_feed'
    record = records.quotes(rows, symbols=symbols, as_of=ctx.as_of,
                            max_age_days=ctx.cfg.max_data_staleness_days, source=source)
    if write:
        record = ctx.workspace.put('quotes', record)
    return _outcome(write, quotes=record)


# -- 8 Policy ---------------------------------------------------------------------
def policy_confirm(ctx, drift_band, confirmed_by, note, write):
    record = records.confirmation(subject='policy', fingerprint=digest(ctx.effective_policy),
                                  confirmed_by=confirmed_by, confirmed_on=ctx.as_of, note=note,
                                  **records.policy_choices(drift_band))
    if write:
        record = ctx.workspace.put('policy', record)
    return _outcome(write, confirmation=record, configuration=ctx.effective_policy)


# -- 11 Proposal ------------------------------------------------------------------
def build_proposal(ctx, *, benchmark_buys=False, stock_trims=False):
    """Readiness, existing lot solve, whole-share fit and emitted-trade review.

    Uses only pinned records and explicit frozen quotes. Raises with the
    underlying gate's message when any of them refuses the inputs.
    """
    from ..composition_workflow import propose
    from ..optimizer.composition import company_risk_coeff, policy_id
    from ..plan_review import review_plan
    from ..planning_inputs import attach_shared_review
    inputs = replace(ctx.inputs, benchmark_equity_buys_only=benchmark_buys, experiment_stock_trims=stock_trims)
    _, model, warnings = ctx.base_inputs
    if ctx.quotes is None:
        raise ValueError('Freeze buy quotes before proposing')
    prices = {s: Decimal(row['price']) for s, row in ctx.quotes['quotes'].items()}
    dates = {s: row['as_of'] for s, row in ctx.quotes['quotes'].items()}
    result = propose(inputs, prices=prices, quote_dates=dates, allow_identifier_matching=True)
    plan = attach_shared_review(result.plan, inputs, model, warnings)
    orders = list(result.orders)
    review = review_plan(plan, ctx.portfolio, orders)
    policy = inputs.composition_policy
    exposure = plan.composition_review['result']
    drift_after = {k: Decimal(v) for k, v in exposure['fixed_target_drift_usd'].items()}
    coeff = company_risk_coeff(plan.composition_review['packet']['model'], inputs.config)
    risk_before = coeff * sum(float(row['drift_usd']) ** 2 for row in exposure['before']['companies'].values())
    risk_after = coeff * sum(float(amount) ** 2 for amount in drift_after.values())
    largest = sorted(drift_after, key=lambda k: abs(drift_after[k]), reverse=True)[:10]
    uncertainty = dict(exposure.get('uncertainty') or {})
    intervals = uncertainty.pop('company_drift_intervals_usd', None)
    if intervals is not None:
        uncertainty['largest_company_drift_intervals_usd'] = {k: intervals[k] for k in largest if k in intervals}
    packet = {k: v for k, v in asdict(policy).items() if k not in ('binary', 'today', 'analysis_scenario')}
    # Preserve the exact solver object for review and export across processes.
    # Its large composition proof already lives in the sealed review artifact.
    from ..joint_store import decimal_json
    retained = json.loads(json.dumps(dict(plan=asdict(replace(plan, composition_review={})),
                                         orders=[asdict(order) for order in orders]),
                                     default=decimal_json, allow_nan=False))
    return dict(
        as_of=ctx.as_of.isoformat(), inputs=ctx.fingerprints(), plan_id=review['plan_id'],
        trades_id=records.trades_identity(plan, orders), solver_status=plan.solver_status,
        objective=TAX_AWARE_OBJECTIVE,
        sells=plain([asdict(s) for s in plan.sells]), buys=plain([asdict(b) for b in plan.buys]),
        orders=plain([asdict(o) for o in orders]),
        intended_buys=plain([asdict(b) for b in result.intended_buys]),
        software=ctx.software, verification=plan.verification,
        diagnostics=plan.diagnostics, order_review={k: v for k, v in plan.verification_receipt.items() if k != 'composition'},
        construction=dict(benchmark_equity_buys_only=benchmark_buys, experiment_stock_trims=stock_trims),
        within_band=bool(exposure['within_band']),
        # A reading aid copied from the native review; review.json holds every company.
        exposure=dict(band_usd=exposure['band_usd'], violations=exposure['violations'],
                      sleeves_before={k: exposure['before'][k] for k in ('equity', 'bonds', 'cash')},
                      sleeves_after={k: exposure['after'][k] for k in ('equity', 'bonds', 'cash')},
                      largest_company_drift_after_usd={k: str(drift_after[k]) for k in largest},
                      companies=len(drift_after), uncertainty=uncertainty or None,
                      normalized_funds_after=dict(
                          actual=exposure['after']['actual_coverage'].get('normalized_funds', {}),
                          target=exposure['after']['target_coverage'].get('normalized_funds', {}))),
        stats=dict(net_benefit=plan.net_benefit, tax_alpha=plan.tax_alpha,
                   company_risk_cost_before_usd=risk_before, company_risk_cost_after_usd=risk_after,
                   net_benefit_including_company_risk_usd=plan.net_benefit + risk_before - risk_after,
                   simplification_value_usd=plan.simplification_value,
                   total_losses_harvested=plan.total_losses_harvested,
                   total_gains_realized=plan.total_gains_realized, transaction_cost=plan.transaction_cost),
        tax_scenarios=plain(plan.tax_scenarios), planning_warnings=list(plan.planning_warnings),
        readiness_id=result.readiness['content_sha256'], policy_id=policy_id(policy),
        export_blockers=review['export_blockers'],
        structured_warnings=plain(review['structured_warnings']),
        unassessed_domains=list(review['warning_assessment']['unassessed_domains']),
        _files=dict(execution=retained, review=plain(json.loads(json.dumps(review, default=str))),
                    readiness=plain(result.readiness), composition_policy=plain(packet),
                    configuration=dict(policy=ctx.effective_policy, tax=ctx.effective_tax,
                                       policy_confirmation=ctx.policy_record, tax_confirmation=ctx.tax_record,
                                       mandate=ctx.mandate, quotes=ctx.quotes)))


def propose(ctx, write):
    """Build a proposal; with `write`, save it with its review and policy packet."""
    built = build_proposal(ctx)
    files = built.pop('_files')
    if not write:
        return _outcome(False, proposal=dict(built, directory=None))
    record = ctx.workspace.save_proposal(built, files)
    return _outcome(True, proposal=record)


def compare(ctx, variant, write):
    """Solve a comparison against the selected proposal without changing the selection."""
    from time import monotonic
    if variant not in ('reference', 'benchmark', 'stock-trims', 'combined'):
        raise ValueError('Unrecognized comparison variant')
    reference = ctx.proposal
    if not reference or reference.get('objective') != TAX_AWARE_OBJECTIVE:
        raise ValueError('Generate and save a tax-aware reference with `portfolio rebalance propose --write` before comparing')
    current = ctx.fingerprints()
    changed = [key for key, value in current.items() if key != 'software'
               and reference['inputs'].get(key) != value]
    if changed:
        raise ValueError('Reference inputs changed: ' + ', '.join(changed))
    started = monotonic()
    built = build_proposal(ctx, benchmark_buys=variant in ('benchmark', 'combined'),
                           stock_trims=variant in ('stock-trims', 'combined'))
    files = built.pop('_files')
    built['comparison'] = dict(variant=variant, reference_sha256=reference['content_sha256'])
    record = ctx.workspace.save_proposal(built, files, select=False) if write else built
    baseline = _comparison_metrics(ctx, reference)
    candidate = _comparison_metrics(ctx, record)
    return _outcome(write, variant=variant, seconds=round(monotonic() - started, 2),
                    directory=record.get('directory'), trades_id=record['trades_id'],
                    verification=record['verification'], stats=record['stats'], within_band=record['within_band'],
                    reference=baseline, change={k: candidate[k] - baseline[k] for k in baseline}, **candidate)


def _comparison_metrics(ctx, record):
    from collections import defaultdict
    remaining = defaultdict(Decimal)
    for lot in ctx.portfolio.lots:
        remaining[lot.symbol] += lot.quantity
    for sell in record['sells']:
        remaining[sell['symbol']] -= Decimal(str(sell['quantity']))
    for order in record['orders']:
        remaining[order['symbol']] += Decimal(str(order['shares']))
    bought = {b['symbol']: b['dollars'] for b in record['buys']}
    company_drift = record['exposure']['largest_company_drift_after_usd']
    tax = record['tax_scenarios']
    return dict(buy_orders=len(record['orders']), lot_sales=len(record['sells']),
                benchmark_bought_usd=bought.get(ctx.mandate['target_fund'], 0),
                turnover_usd=sum(bought.values()) + sum(s['market_value'] for s in record['sells']),
                closed_positions=sum(abs(q) < Decimal('0.0000001') for q in remaining.values()),
                max_identified_company_drift_usd=max((abs(float(v)) for v in company_drift.values()), default=0),
                us_incremental_tax_usd=tax['us_incremental_tax_usd'],
                ca_incremental_tax_cad=tax['ca']['reference']['ca_incremental_tax_cad'],
                transaction_cost_usd=record['stats']['transaction_cost'])
