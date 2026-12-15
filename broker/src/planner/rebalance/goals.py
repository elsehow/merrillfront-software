"""The verifiable goals on the way to a valid rebalance proposal, and their checks.

Each check is read-only and delegates to the loader, store, resolver or native
readiness inspector that already owns the rule. A check may be run at any time
and in any order; a goal whose dependencies are not satisfied reports `waiting`
instead of guessing.

Goal 9 describes an optional household policy study. Goal 12 rechecks the
reviewed proposal in the broker before an order export.
"""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from datetime import date, timedelta
from decimal import Decimal
import subprocess

import yaml

from ..loader import ParseError
from . import envelope
from .context import POLICY_CONFIRM_COMMAND
from .envelope import GoalResult, action
from .workspace import digest

CMD = 'portfolio rebalance'
EXPECTED_ERRORS = (ValueError, OSError, KeyError, ArithmeticError, subprocess.SubprocessError,
                   yaml.YAMLError, ParseError)


@dataclass(frozen=True)
class Goal:
    slug: str
    number: int
    title: str
    layer: str
    depends_on: tuple = ()
    check: Callable | None = None
    external: str | None = None


def _days(value, count):
    return date.fromisoformat(str(value)[:10]) + timedelta(days=count)


def _short(value, limit=1500):
    text = value if isinstance(value, str) else str(value)
    return text if len(text) <= limit else text[:limit] + ' … (truncated)'


# -- 1 Portfolio --------------------------------------------------------------
def check_portfolio(ctx, r):
    positions, realized = ctx.export_pair
    portfolio = ctx.portfolio
    limit = ctx.cfg.max_data_staleness_days
    r.fingerprint = ctx.portfolio_fingerprint
    r.evidence.update(positions=str(positions), realized=str(realized), report_date=str(portfolio.export_date),
                      lots=len(portfolio.lots), symbols=ctx.held_symbols, total_value_usd=str(portfolio.total_value),
                      cash_usd=str(portfolio.cash.amount), max_age_days=limit)
    fresh_report = action('user', 'Download a current IBKR Activity Flex report (Household Snapshot) and give the '
                                  'agent its path; the agent then validates and activates it with '
                                  f'`{CMD} portfolio import REPORT.xml --write`.')
    if portfolio.export_date is None:
        r.block('report_date_missing', 'portfolio', 'The selected report has no report date.', next_action=fresh_report)
    else:
        age = (ctx.as_of - portfolio.export_date).days
        r.evidence['age_days'] = age
        if age < 0:
            r.block('report_future_dated', 'portfolio',
                    f'The selected report is dated {portfolio.export_date}, after the evaluation date {ctx.as_of}.',
                    dict(report_date=portfolio.export_date, evaluated_on=ctx.as_of))
        elif age > limit:
            r.block('report_stale', 'portfolio',
                    f'Report dated {portfolio.export_date} is {age} days old; the limit is {limit}.',
                    dict(report_date=portfolio.export_date, age_days=age, max_age_days=limit), fresh_report)
        r.expire(_days(portfolio.export_date, limit))
    for warning in portfolio.data_warnings:
        # Same split as the order-export gate: only US-prefixed notes are advisory.
        advisory = warning.startswith('US ')
        r.add('source_evidence', 'caution' if advisory else 'blocker', 'portfolio', warning,
              next_action=None if advisory else fresh_report)
    return r.finish(f'report {portfolio.export_date} · {len(portfolio.lots)} lots · {len(ctx.held_symbols)} symbols')


# -- 2 Compositions -----------------------------------------------------------
def check_compositions(ctx, r):
    try:
        status = ctx.composition_status
    except EXPECTED_ERRORS as error:
        r.block('composition_store_unavailable', 'compositions', str(error),
                next_action=action('agent', 'Create or correct the fund composition catalog (format in '
                                            'docs/rebalance-cli.md) and name it and a store directory under '
                                            '`composition` in rebalance.json. Its age and acceptance limits are '
                                            'owner decisions: ask, do not fill them in.'))
        return r.finish('composition catalog or store is missing or invalid')
    policy = ctx.store.catalog['policy']
    required = ctx.required_funds
    r.evidence.update(required=required, registered=sorted(status), direct_securities=ctx.direct_symbols)
    r.fingerprint = digest({s: (status.get(s) or {}).get('accepted') for s in required})
    if ctx.mandate is None:
        r.caution('benchmark_unselected', 'target',
                  'The benchmark is not confirmed yet (goal 5); its composition is required once it is.')
    for symbol in ctx.accepted_unsourced:
        r.caution('unsourced_accepted', 'fund:' + symbol,
                  'Accepted without a usable source: its whole value counts against the unidentified-stock budget.')
    refresh = action('agent', 'Refresh due registered sources (private runtime only), or import the provider '
                              'download with `compositions import`.', f'{CMD} compositions refresh --write')
    ready, dates = 0, []
    for symbol in required:
        scope, row = 'fund:' + symbol, status.get(symbol)
        if row is None and symbol != (ctx.mandate or {}).get('target_fund'):
            r.block('exposure_source_missing', 'security:' + symbol,
                    'Neither a registered fund nor listed as a directly held company.',
                    next_action=action('agent', 'If this is a fund, register its source in the composition catalog '
                                                'and import it. If it is a single company, run `direct generate`. '
                                                'If no usable source exists, the owner may accept it as unidentified '
                                                'with `mandate confirm --accept-unsourced SYMBOL`.'))
            continue
        if row is None:
            r.block('source_unregistered', scope, 'The benchmark has no registered source in the composition catalog.',
                    next_action=action('agent', 'Register the provider, official page and exact download URL for '
                                                'this fund in the catalog named by rebalance.json, then import it.'))
            continue
        evidence = dict(holdings_as_of=row['as_of'], checked_on=row['checked_on'], accepted=row['accepted'],
                        pending=row['pending'], refresh_due=row['refresh_due'])
        if row['pending']:
            r.block('change_needs_review', scope,
                    'A large or backdated composition change is quarantined and needs an explicit decision.', evidence,
                    action('user', 'Decide whether the pending composition change is genuine; the agent records your '
                                   f'reason with `{CMD} compositions accept --symbol {symbol} --snapshot '
                                   f'{row["pending"]} --reason "..." --write`.'))
        other = [w for w in row['warnings'] if w != 'Composition change needs review']
        if other and all('days old' in w or 'days ago' in w for w in other):
            r.block('composition_stale', scope, '; '.join(other), evidence,
                    action('user', 'Supply a newer holdings file for this fund, or say how old its holdings may '
                                   'be; the agent then raises that provider\'s limit in the catalog.'))
        elif other:
            r.block('composition_not_ready', scope, '; '.join(other), evidence,
                    action('agent', 'Import a usable provider file with `compositions import` (or `compositions '
                                    'refresh` in the private runtime). If the file cannot be used at all, the '
                                    'owner may accept the fund as unidentified: `mandate confirm '
                                    f'--accept-unsourced {symbol}` with an unidentified-stock budget.'))
        elif not row['pending']:
            ready += 1
            if row['refresh_due']:
                r.caution('refresh_due', scope, 'Still within limits, but a provider check is due.', evidence, refresh)
        if row['as_of'] and row['checked_on']:
            dates.append(row['as_of'])
            provider = ctx.store.catalog['sources'][symbol]['provider']
            r.expire(_days(row['as_of'], policy['max_holdings_age_days'][provider]))
            r.expire(_days(row['checked_on'], policy['max_checked_age_days']))
    oldest = f' · oldest {min(dates)[5:]}' if dates else ''
    unsourced = f' · {len(ctx.accepted_unsourced)} unsourced' if ctx.accepted_unsourced else ''
    return r.finish(f'{ready} of {len(required)} funds ready{unsourced}{oldest}')


# -- 3 Pinned bundle ----------------------------------------------------------
def check_bundle(ctx, r):
    freeze = action('agent', 'Freeze the accepted compositions of the required funds.', f'{CMD} bundle freeze --write')
    record = ctx.bundle_record
    required = ctx.required_funds
    r.evidence['required'] = required
    if record is None:
        r.block('bundle_not_pinned', 'bundle', 'No composition bundle is pinned in this workspace.', next_action=freeze)
        return r.finish('not pinned')
    bundle = record['bundle']
    r.fingerprint = bundle['content_sha256']
    r.evidence.update(frozen_on=bundle['frozen_on'], funds=sorted(bundle['snapshots']),
                      composition_id=bundle['composition_id'])
    ctx._shared()
    from tools.facts.compositions import load_bundle
    try:
        _, receipts = load_bundle(bundle, ctx.as_of)
    except ValueError as error:
        r.block('bundle_invalid_or_stale', 'bundle', str(error), next_action=freeze)
        return r.finish('pinned bundle is no longer usable')
    missing = sorted(set(required) - set(bundle['snapshots']))
    if missing:
        r.block('bundle_incomplete', 'bundle', 'The pinned bundle lacks required funds: ' + ', '.join(missing),
                dict(missing=','.join(missing)), freeze)
    behind = sorted(s for s, snapshot in bundle['snapshots'].items()
                    if s in ctx.composition_status and ctx.composition_status[s]['accepted'] != snapshot['content_sha256'])
    if behind:
        r.block('bundle_behind_store', 'bundle',
                'Newer accepted compositions exist for: ' + ', '.join(behind), dict(funds=','.join(behind)), freeze)
    for receipt in receipts:
        r.expire(_days(receipt['as_of'], bundle['policy']['max_holdings_age_days'][receipt['provider']]))
        r.expire(_days(receipt['checked_on'], bundle['policy']['max_checked_age_days']))
    if ctx.cfg.composition_policy_path is not None:
        r.note('config_policy_file_ignored', 'bundle',
               'config.yaml also names a composition policy file. These commands use the workspace records; '
               'each saved proposal includes an equivalent composition-policy.json.',
               dict(config_policy=ctx.cfg.composition_policy_path))
    return r.finish(f'{len(bundle["snapshots"])} funds · frozen {bundle["frozen_on"]}')


# -- 4 Identity ---------------------------------------------------------------
def check_identity(ctx, r, detail_limit=20):
    if not ctx.uses_registry:
        # Exact shared identifiers, no issuer registry. Unmatched stock dollars are
        # measured by native readiness against the unidentified-stock budget.
        usable = [row for row in ctx.direct_rows if len(str(row.get('cusip') or '')) == 9
                  or len(str(row.get('sedol') or '')) == 7]
        for row in ctx.direct_rows:
            if row not in usable:
                r.block('direct_identifier_missing', 'security:' + row['ticker'],
                        'This directly held company has no CUSIP or SEDOL to match on.',
                        next_action=action('agent', 'Add its CUSIP or SEDOL to the direct securities file, or '
                                                    'regenerate the file from a report that carries identifiers.',
                                           f'{CMD} direct generate --write'))
        r.fingerprint = digest(dict(basis='identifiers_only_v1', direct=ctx.direct_rows,
                                    bundle=ctx.bundle_record['bundle']['content_sha256']))
        r.evidence.update(identity_basis='identifiers_only_v1', direct_securities=len(ctx.direct_rows))
        r.caution('issuer_relationship_unverified', 'portfolio',
                  'Securities are matched by shared CUSIP issuer or SEDOL. This does not establish every '
                  'parent, share-class or depositary-receipt relationship.')
        return r.finish(f'identifier matching · {len(usable)} of {len(ctx.direct_rows)} direct usable')
    try:
        master = ctx.master
    except EXPECTED_ERRORS as error:
        r.block('issuer_registry_missing', 'identity', str(error),
                next_action=action('agent', 'Create or locate the dated security master registry and name it as '
                                            '`composition.security_master` in the workspace rebalance.json.'))
        return r.finish('no security master selected')
    bundle = ctx.bundle_record['bundle']
    ctx._shared()
    from tools.facts.security_master import resolve_bundle
    resolution = resolve_bundle(master, bundle, ctx.direct_rows, evaluated_on=ctx.as_of.isoformat())
    counts = resolution['counts']
    total, resolved = sum(counts.values()), counts.get('resolved', 0)
    r.fingerprint = resolution['content_sha256']
    r.evidence.update(master_id=resolution['master_id'], bundle_id=resolution['bundle_id'], counts=counts)
    budget = ctx.mandate.get('max_unidentified_weight') if ctx.mandate else None
    exceptions = resolution['exceptions']
    if exceptions:
        weights: dict[str, float] = {}
        for item in exceptions.values():
            for seen in item['occurrences']:
                key = seen.get('fund') or 'direct:' + str(seen.get('symbol'))
                weights[key] = weights.get(key, 0) + float(seen.get('weight_decimal') or 0)
        review = action('agent', 'Resolve each exception with dated identifier or issuer evidence through the shared '
                                 'security master tools (`tools.facts.security_master review`), then point '
                                 'rebalance.json at the new registry.')
        # With an explicit unidentified-stock budget the native check decides; without one any gap blocks.
        severity = 'caution' if budget is not None else 'blocker'
        r.add('identity_unresolved', severity, 'portfolio',
              f'{len(exceptions)} securities are not resolved to an issuer as of the evaluation date.',
              dict(exceptions=len(exceptions), unresolved_published_weight_by_source=weights,
                   unidentified_stock_budget=budget), review)
        for key, item in list(exceptions.items())[:detail_limit]:
            r.add('identity_exception', severity, 'observation:' + key[:16], '; '.join(item['reasons']),
                  dict(observation=_short(item['observation'], 400), candidates=','.join(item['candidates']),
                       occurrences=len(item['occurrences'])))
        if len(exceptions) > detail_limit:
            r.note('identity_exceptions_truncated', 'portfolio',
                   f'Only the first {detail_limit} exceptions are listed; '
                   '`tools.facts.security_master resolve` writes them all.')
    return r.finish(f'{resolved} of {total} rows resolved')


# -- 5 Target / mandate -------------------------------------------------------
def check_mandate(ctx, r):
    from . import records
    try:
        name, weights = ctx.target
        r.evidence['optimizer_asset_class_target'] = dict(name=name, weights={k: str(v) for k, v in weights.items()})
    except EXPECTED_ERRORS:
        pass  # reported by the policy goal, which owns that input
    mandate = ctx.mandate
    if mandate is None:
        r.ask('mandate', 'Which benchmark fund, target basis and identity basis, sleeve allocation (equity, bond, '
                         'REIT, cash) and maximum company drift should this rebalance use? State explicitly, or as '
                         'none, any unidentified-stock budget and any limit on the fund share that may be ignored.',
              short='choose benchmark, sleeves, company band and tolerances',
              command=f'{CMD} mandate confirm --target-fund VT --target-basis published_stock_only_v1 '
                      '--identity-basis identifiers_only_v1 --equity E --bond B --reit R --cash C '
                      '--max-company-drift D [--max-unidentified U] [--max-ignored-fund-weight I] '
                      '--confirmed-by NAME --write')
        return r.finish('not confirmed')
    try:
        records.mandate(**{k: mandate.get(k) for k in ('target_fund', 'target_basis', 'identity_basis', 'allocation',
                                                        'max_company_drift_weight', 'max_unidentified_weight',
                                                        'max_ignored_fund_weight', 'unsourced_as_unidentified',
                                                        'note')},
                        confirmed_by=mandate.get('confirmed_by'),
                        confirmed_on=date.fromisoformat(mandate['confirmed_on']))
    except EXPECTED_ERRORS as error:
        r.block('mandate_invalid', 'mandate', str(error),
                next_action=action('user', 'Confirm a corrected mandate.'))
    r.fingerprint = mandate['content_sha256']
    r.evidence.update({k: mandate.get(k) for k in (
        'target_fund', 'target_basis', 'identity_basis', 'allocation', 'max_company_drift_weight',
        'max_unidentified_weight', 'max_ignored_fund_weight', 'unsourced_as_unidentified', 'confirmed_by',
        'confirmed_on', 'note')})
    _compare_with_optimizer_target(ctx, r, mandate)
    tolerances = ''.join(f' · {label} ≤{mandate[key]}' for key, label in (
        ('max_unidentified_weight', 'unmatched'), ('max_ignored_fund_weight', 'ignored')) if mandate.get(key))
    return r.finish(f'{mandate["target_fund"]} · equity {mandate["allocation"]["equity"]} · '
                    f'band {mandate["max_company_drift_weight"]}{tolerances}')


def _compare_with_optimizer_target(ctx, r, mandate):
    """The sleeves set company targets; the lot optimizer follows config.yaml's
    asset-class target. They are separate inputs and must describe one allocation."""
    try:
        name, weights = ctx.target
    except EXPECTED_ERRORS:
        return  # the policy goal reports an unusable target
    invested = sum((v for k, v in weights.items() if k != 'Cash'), Decimal(0))
    bond = weights.get('Bonds', Decimal(0))
    implied = dict(bond=bond, cash=1 - invested, equity_and_reit=invested - bond)
    sleeves = {k: Decimal(v) for k, v in mandate['allocation'].items()}
    stated = dict(bond=sleeves['bond'], cash=sleeves['cash'], equity_and_reit=sleeves['equity'] + sleeves['reit'])
    evidence = dict(mandate_sleeves=stated, optimizer_target=implied, allocation_name=name, tolerance=ctx.cfg.tolerance)
    # The sleeves describe the whole household; the lot optimizer's target
    # describes only this account. Held-elsewhere balances are fixed, so the
    # household the optimizer aims for is its target plus those balances.
    outside = {key: Decimal(0) for key in implied}
    for holding in ctx.workspace.additional_holdings:
        key = {'Equity': 'equity_and_reit', 'Reit': 'equity_and_reit', 'Bond': 'bond', 'Cash': 'cash'}[holding['asset_class']]
        outside[key] += Decimal(str(holding['value_usd']))
    if any(outside.values()):
        account = Decimal(ctx.portfolio.total_value)
        household = account + sum(outside.values(), Decimal(0))
        if household <= 0:
            raise ValueError('Household value must be positive')
        implied = {k: (account * implied[k] + outside[k]) / household for k in implied}
        evidence.update(account_target=evidence['optimizer_target'], optimizer_target=implied,
                        account_usd=account, held_elsewhere_usd=outside)
    apart = {k: stated[k] - implied[k] for k in stated if abs(stated[k] - implied[k]) > ctx.cfg.tolerance}
    if apart:
        r.block('sleeves_differ_from_asset_class_target', 'mandate',
                f'The confirmed sleeves and the lot optimizer\'s "{name}" target in config.yaml disagree on: '
                + ', '.join(sorted(apart)) + '.', {k: str(v) for k, v in evidence.items()},
                action('user', 'Say which allocation is intended. The agent then re-confirms the mandate or changes '
                               '`allocations` in the broker config.yaml (weight left unallocated there is cash).'))
    else:
        r.note('sleeves_match_asset_class_target', 'mandate',
               f'The sleeves agree with the lot optimizer\'s "{name}" target within the configured tolerance.',
               {k: str(v) for k, v in evidence.items()})


# -- 6 Tax configuration ------------------------------------------------------
def check_tax(ctx, r):
    repair = action('agent', 'Correct tax_profile.yaml with `tax set`, or the tax facts in the household plan, '
                             'then check again.', f'{CMD} tax set --filing-status STATUS --write')
    try:
        tax = ctx.effective_tax
    except EXPECTED_ERRORS as error:
        r.block('tax_configuration_invalid', 'tax', str(error), next_action=repair)
        return r.finish('not loadable')
    r.fingerprint = digest(tax)
    r.evidence['configuration'] = tax
    r.evidence['model'] = 'US federal and Canadian federal plus British Columbia, each before credits'
    try:
        inputs, model, warnings = ctx.base_inputs
    except EXPECTED_ERRORS as error:
        r.block('tax_model_unavailable', 'tax', str(error),
                next_action=action('agent', 'This comes from the household plan, its Canadian basis file or the '
                                            'selected report, not tax_profile.yaml. Fix it there with the owner '
                                            '(Merrillfront owns those files), then check again.'))
        return r.finish('joint tax model cannot be built')
    ytd = inputs.ytd
    r.evidence['observed_year_to_date'] = dict(
        short_term_gains=str(ytd.st_gains), short_term_losses=str(ytd.st_losses),
        long_term_gains=str(ytd.lt_gains), long_term_losses=str(ytd.lt_losses),
        canada_ytd_cad=model.ca_ytd, canada_ytd_range_cad=[model.ca_ytd_low, model.ca_ytd_high],
        cad_per_usd=model.fx, projected_distributions_usd=model.dividends)
    for warning in warnings:
        r.caution('planning_assumption', 'tax', warning)
    r.note('tax_provenance', 'tax', model.provenance)
    record = ctx.tax_record
    confirm = f'{CMD} tax confirm --confirmed-by NAME --write'
    if record is None:
        r.ask('tax_configuration', 'Review the effective tax configuration with the owner against their whole '
                                   'situation (filing status, residency, incomes, carryovers, loss bank, elections) '
                                   'and record their confirmation.', short='confirm the tax configuration',
              command=confirm)
    elif record['fingerprint'] != r.fingerprint:
        r.ask('tax_configuration_changed', 'The tax configuration changed since it was confirmed; review the '
                                           'differences with the owner and confirm again.',
              short='re-confirm the changed tax configuration', command=confirm,
              confirmed_on=record['confirmed_on'])
    else:
        r.evidence['confirmed'] = dict(by=record['confirmed_by'], on=record['confirmed_on'], note=record.get('note'))
    r.unassessed += ['tax_completeness', 'household_wash_sale_and_superficial_loss_scope', 'foreign_tax_credits']
    carry = tax['us_capital_loss_carryover']['as_of_year']
    return r.finish(f'{tax["filing_status"]} · tables {tax["statutory_tables_year"]} · US carryover as of {carry}')


# -- 7 Market snapshot --------------------------------------------------------
def check_market(ctx, r):
    limit = ctx.cfg.max_data_staleness_days
    needed = ctx.buyable_symbols
    freeze = action('agent', 'Freeze dated buy quotes for every eligible purchase and swap partner.',
                    f'{CMD} quotes freeze --write')
    r.evidence.update(buy_candidates=needed, max_age_days=limit, holdings_marked_on=ctx.portfolio.price_as_of)
    try:
        from ..facts import export_fx_cad_usd
        r.evidence['report_cad_to_usd'] = str(export_fx_cad_usd(ctx.export_pair[0]))
    except EXPECTED_ERRORS as error:
        r.caution('fx_unavailable', 'market', str(error))
    quotes = ctx.quotes
    if quotes is None:
        r.block('quotes_not_frozen', 'market', 'No frozen buy quotes are pinned in this workspace.', next_action=freeze)
        return r.finish('not frozen')
    r.fingerprint = quotes['content_sha256']
    r.evidence.update(frozen_on=quotes['frozen_on'], source=quotes['source'], quotes=quotes['quotes'])
    dates = []
    for symbol in needed:
        row = quotes['quotes'].get(symbol)
        if row is None:
            r.block('quote_missing', 'quote:' + symbol, 'No frozen quote for this possible purchase.',
                    next_action=freeze)
            continue
        age = (ctx.as_of - date.fromisoformat(row['as_of'])).days
        if not 0 <= age <= limit:
            r.block('quote_stale', 'quote:' + symbol,
                    f'Quote dated {row["as_of"]} is {age} days old; the limit is {limit}.',
                    dict(quote_date=row['as_of'], age_days=age, max_age_days=limit), freeze)
        dates.append(row['as_of'])
        r.expire(_days(row['as_of'], limit))
    oldest = f' · oldest {min(dates)}' if dates else ''
    return r.finish(f'{len(dates)} of {len(needed)} buy quotes{oldest}')


# -- 8 Policy -----------------------------------------------------------------
def check_policy(ctx, r):
    policy = ctx.effective_policy
    r.fingerprint = digest(policy)
    r.evidence['configuration'] = policy
    record = ctx.policy_record
    confirm = POLICY_CONFIRM_COMMAND
    status = 'confirmation required'
    if record is None:
        r.ask('policy', 'Confirm the trading policy with the owner (eligible purchases, cash reserve, costs, planned '
                        'cash needs, restrictions). Ask whether to change the asset-class drift band.',
              short='confirm the trading policy', command=confirm)
    elif ctx.policy_objective_error:
        r.ask('policy_objective_unsupported', ctx.policy_objective_error + ' Review and reconfirm the trading policy.',
              short='reconfirm the trading policy for the tax-aware objective', command=confirm,
              objective=record.get('objective'), drift_band=record.get('drift_band'), confirmed_on=record['confirmed_on'])
    elif record['fingerprint'] != r.fingerprint:
        r.ask('policy_changed', 'The trading policy changed since it was confirmed. Review it with the owner and '
                                'confirm again.', short='reconfirm the changed trading policy', command=confirm,
              confirmed_on=record['confirmed_on'])
    else:
        status = record['objective']
        r.evidence['confirmed'] = dict(by=record['confirmed_by'], on=record['confirmed_on'],
                                       objective=record['objective'], drift_band=record.get('drift_band'),
                                       note=record.get('note'))
    return r.finish(f'{len(ctx.cfg.eligible_funds)} eligible buys · reserve ${ctx.cfg.min_cash_reserve} · {status}')


# -- 10 Readiness -------------------------------------------------------------
def check_readiness(ctx, r):
    from ..composition_workflow import readiness
    report = readiness(ctx.inputs, allow_identifier_matching=True)
    r.fingerprint = report['content_sha256']
    projection = report.get('projection') or {}
    r.evidence['coverage_usd'] = {side: {k: (projection.get(side + '_coverage') or {}).get(k) for k in (
        'mapped_company_usd', 'unidentified_published_stock_usd', 'outside_published_stock_basis_usd',
        'missing_source_usd', 'normalized_funds')} for side in ('actual', 'target')}
    for blocker in report['blockers']:
        r.block(blocker['code'], blocker['scope'], blocker['next_action'],
                dict(detail=_short(blocker.get('detail') or '')), action('agent', blocker['next_action']))
    for warning in report['warnings']:
        if warning['code'] == 'existing_gate_blocked':
            continue  # already reported above with its original gate code
        step = action('agent', warning['next_action']) if warning.get('next_action') else None
        r.add(warning['code'], warning['severity'], warning['scope'], warning['message'],
              warning.get('evidence') or {}, step)
    r.unassessed += list(report['warning_assessment']['unassessed_domains'])
    r.evidence.update(
        target_fund=report['target_fund'], target_basis=report['target_basis'], mandate=report['mandate'],
        bundle_id=report['bundle_id'], engine_id=report.get('engine_id'),
        identity_counts=report.get('identity_counts'),
        sources=[{k: s[k] for k in ('symbol', 'held', 'candidate', 'target', 'asset_class', 'source_date',
                                    'holding_value_usd', 'identity_rows', 'resolved_rows')}
                 for s in report['sources']])
    if not report['optimizer_inputs_ready'] and not r.blockers:
        r.block('inputs_not_ready', 'portfolio', 'The native readiness inspection did not accept these inputs.')
    budget = (report.get('native_model') or {}).get('uncertainty')
    used = ''
    if budget:
        r.evidence['unidentified_budget_usd'] = budget['maximum_usd']
        r.evidence['unidentified_actual_usd'] = budget['actual_usd']
        used = f' · unmatched ${float(budget["actual_usd"]):,.0f} of ${float(budget["maximum_usd"]):,.0f}'
    return r.finish('inputs accepted' + used if report['optimizer_inputs_ready']
                    else f'{len(report["blockers"])} unmet requirements')


# -- 11 Proposal --------------------------------------------------------------
def check_proposal(ctx, r, replay=False):
    propose = action('agent', 'Solve, size whole shares and validate the emitted trades.', f'{CMD} propose --write')
    record = ctx.proposal
    if record is None:
        r.block('no_proposal', 'proposal', 'No proposal has been saved in this workspace.', next_action=propose)
        return r.finish('not generated')
    current = ctx.fingerprints()
    changed = sorted(k for k in current if record['inputs'].get(k) != current[k])
    r.fingerprint = record['content_sha256']
    r.evidence.update(plan_id=record['plan_id'], trades_id=record['trades_id'], generated_for=record['as_of'],
                      exposure=record['exposure'], tax_scenarios=record['tax_scenarios'],
                      solver_status=record['solver_status'], sells=len(record['sells']), orders=len(record['orders']),
                      stats=record['stats'], directory=record['directory'], inputs=record['inputs'])
    if changed:
        r.block('proposal_outdated', 'proposal',
                'Inputs changed since this proposal was generated: ' + ', '.join(changed),
                {k: f'{record["inputs"].get(k)} -> {current[k]}' for k in changed}, propose)
    from ..optimizer.types import search_passed
    if not search_passed(record["solver_status"], record.get("diagnostics")):
        r.block('solver_not_optimal', 'proposal', f'Solver status is {record["solver_status"]}.', next_action=propose)
    if not record['within_band']:
        r.block('company_band_breached', 'proposal',
                'The emitted whole-share trades leave company drift outside the confirmed band.', next_action=propose)
    if replay and not changed:
        from .actions import build_proposal
        again = build_proposal(ctx)
        if again['trades_id'] != record['trades_id']:
            r.block('replay_differs', 'proposal', 'Solving the same pinned inputs again produced different trades.',
                    dict(saved=record['trades_id'], replay=again['trades_id']), propose)
        else:
            r.note('replay_matched', 'proposal', 'Solving the same pinned inputs again reproduced the saved trades.',
                   dict(trades_id=record['trades_id']))
    off = {name: row for name, row in record['exposure']['sleeves_after'].items()
           if row.get('drift_weight') is not None and abs(Decimal(row['drift_weight'])) > ctx.cfg.tolerance}
    if off:
        # The band this goal certifies is the company band; sleeves are reported, not enforced, here.
        r.caution('sleeves_off_target', 'proposal',
                  'After these trades these sleeves differ from the mandate by more than the configured tolerance: '
                  + ', '.join(sorted(off)) + '. "Within band" refers to company drift only.',
                  {name: f'actual ${float(row["actual_usd"]):,.0f} vs target ${float(row["target_usd"]):,.0f}'
                   for name, row in off.items()},
                  action('user', 'Decide whether to accept the sleeve drift or change the eligible funds.'))
    for finding in record['structured_warnings']:
        if finding['severity'] == 'caution':
            r.caution(finding['code'], finding['scope'], finding['message'], finding.get('evidence') or {})
    r.note('not_order_authority', 'order_export',
           'A proposal is a solver result for review. Order export keeps its own gates, including lot identity, '
           'source freshness and settled USD.', dict(export_blockers=' | '.join(record['export_blockers'])))
    r.unassessed += list(record['unassessed_domains'])
    r.expire(ctx.as_of)  # bound to this evaluation date; tomorrow it must be regenerated
    sleeves = ' · sleeves off target: ' + ', '.join(sorted(off)) if off else ''
    return r.finish(f'{len(record["sells"])} lot sales · {len(record["orders"])} buy orders{sleeves} · '
                    f'trades {record["trades_id"][:8]}')


INPUTS, GATES, RESULT, BEYOND = 'Inputs', 'Gates', 'Result', 'Beyond this CLI'
_LEAVES = ('portfolio', 'compositions', 'bundle', 'identity', 'mandate', 'tax', 'market', 'policy')
GOALS = (
    Goal('portfolio', 1, 'Portfolio', INPUTS, check=check_portfolio),
    Goal('compositions', 2, 'Compositions', INPUTS, check=check_compositions),
    Goal('bundle', 3, 'Pinned bundle', INPUTS, ('compositions', 'mandate'), check_bundle),
    Goal('identity', 4, 'Identity', INPUTS, ('bundle',), check_identity),
    Goal('mandate', 5, 'Target / mandate', INPUTS, check=check_mandate),
    Goal('tax', 6, 'Tax configuration', INPUTS, check=check_tax),
    Goal('market', 7, 'Market snapshot', INPUTS, check=check_market),
    Goal('policy', 8, 'Policy', INPUTS, check=check_policy),
    Goal('recommendation', 9, 'Household recommendation', BEYOND,
         external='Optional lifetime policy study.'),
    Goal('readiness', 10, 'Readiness', GATES, _LEAVES, check_readiness),
    Goal('proposal', 11, 'Proposal', RESULT, ('readiness',), check_proposal),
    Goal('review', 12, 'Export review', BEYOND,
         external='Broker export rechecks the reviewed trades and available cash.'),
)
BY_SLUG = {g.slug: g for g in GOALS}
_ORDER = ('portfolio', 'compositions', 'mandate', 'tax', 'market', 'policy', 'bundle', 'identity',
          'readiness', 'proposal', 'recommendation', 'review')


def _closure(slug):
    result = {slug}
    for dependency in BY_SLUG[slug].depends_on:
        result |= _closure(dependency)
    return result


def evaluate(ctx, only=None, **options):
    """Check every goal (or one goal and what it depends on) at the context's date.

    `options` are passed to the check of the goal named by `only`.
    """
    if only is not None and only not in BY_SLUG:
        raise ValueError('Unknown goal: ' + only + '. Goals: ' + ', '.join(g.slug for g in GOALS))
    wanted = set(BY_SLUG) if only is None else _closure(only)
    results: dict[str, GoalResult] = {}
    for slug in _ORDER:
        if slug not in wanted:
            continue
        goal = BY_SLUG[slug]
        r = GoalResult(goal=slug, number=goal.number, title=goal.title, evaluated_on=ctx.as_of.isoformat(),
                       depends_on=list(goal.depends_on))
        if goal.external:
            r.status, r.summary = envelope.UNASSESSED, goal.external
            r.unassessed.append(slug)
        else:
            r.waiting_on = [d for d in goal.depends_on if results[d].status != envelope.SATISFIED]
            if r.waiting_on:
                r.status = envelope.WAITING
                r.summary = 'waiting on ' + ', '.join(str(BY_SLUG[d].number) for d in
                                                      sorted(r.waiting_on, key=lambda d: BY_SLUG[d].number))
            else:
                try:
                    assert goal.check is not None
                    goal.check(ctx, r, **(options if slug == only else {}))
                except EXPECTED_ERRORS as error:
                    # The underlying loader's own message is the finding; nothing is assumed.
                    r.block('check_failed', slug, str(error) or type(error).__name__)
                    r.finish('could not be checked')
                if r.status == envelope.SATISFIED:
                    # A goal cannot outlive the inputs it was verified against.
                    for dependency in goal.depends_on:
                        lapses = results[dependency].expires_on
                        if lapses:
                            r.expire(date.fromisoformat(lapses))
        results[slug] = r
    return {g.slug: results[g.slug] for g in GOALS if g.slug in results}


def in_scope(results):
    return [r for r in results.values() if not BY_SLUG[r.goal].external]


def complete(results):
    return all(r.status == envelope.SATISFIED for r in in_scope(results))
