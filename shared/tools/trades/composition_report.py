"""Render retained native composition packets. No accounting or ranking model."""
import argparse
from datetime import date
from decimal import Decimal
import json
from pathlib import Path
import re

from tools.comparison.contract import digest, seal
from tools.trades.composition import IDENTITY_BASES


def _decimal(value):
    result = Decimal(str(value))
    if not result.is_finite():
        raise ValueError('Non-finite report value')
    return result


def _money(value):
    return f'${_decimal(value):,.2f}'


def _projection(title, projection, limit):
    lines = [f'## {title}', '',
        f"Portfolio: {_money(projection['portfolio_usd'])}",
        f"Target: {projection['target_fund']} / {projection['target_basis']}",
        f"Stock denominator: {projection['target_stock_denominator'] or 'not normalized'}",
        f"Complete published-stock coverage: {projection['complete_published_stock_coverage']}",
        f"Full company coverage: {projection['complete_coverage']}", '',
        '| Native coverage category | Actual | Target |', '| --- | ---: | ---: |']
    labels = [('mapped_company_usd', 'Identified companies'),
              ('unidentified_published_stock_usd', 'Published stocks: unknown company'),
              ('outside_published_stock_basis_usd', 'Outside published stock basis (NOT inferred cash)'),
              ('missing_source_usd', 'Missing source/security identity'),
              ('legacy_unclassified_usd', 'Legacy unclassified'),
              ('arithmetic_rounding_adjustment_usd', 'Arithmetic residue already included above')]
    for key, label in labels:
        lines.append(f"| {label} | {_money(projection['actual_coverage'][key])} | {_money(projection['target_coverage'][key])} |")
    lines += ['', 'Unquantified flags (not cleared by a zero dollar gap):']
    for side in ('actual', 'target'):
        coverage = projection[side + '_coverage']
        for key in ('unweighted_stock_symbols', 'estimated_identity_symbols', 'legacy_unverified_symbols', 'reported_nonstock_symbols'):
            lines.append(f"- {side} {key}: {', '.join(coverage[key]) or 'none'}")
    lines += ['', 'Instrument sleeves below are NOT economic look-through asset allocation.', '',
              '| Marked sleeve | Actual | Target | Drift |', '| --- | ---: | ---: | ---: |']
    for key in ('equity', 'bonds', 'cash'):
        row = projection[key]
        lines.append(f"| {key} | {_money(row['actual_usd'])} | {_money(row['target_usd'])} | {_money(row['drift_usd'])} |")
    lines += ['', f'Largest {limit} known-company dollar drifts (unresolved exposures are not zero):', '',
              '| Company grouping | Actual | Target | Drift |', '| --- | ---: | ---: | ---: |']
    # Presentation ordering only; these are native-computed amounts.
    rows = sorted(projection['companies'].items(), key=lambda item: (-abs(_decimal(item[1]['drift_usd'])), item[0]))
    for company, row in rows[:limit]:
        lines.append(f"| {company} | {_money(row['actual_usd'])} | {_money(row['target_usd'])} | {_money(row['drift_usd'])} |")
    return lines


def render(packet, *, limit=20):
    """Validate content bindings, not source truth, freshness-now or authenticity."""
    if type(limit) is not int or not 1 <= limit <= 100:
        raise ValueError('Report company limit must be in [1,100]')
    try:
        if packet['schema_version'] != 1 or seal(packet) != packet or packet['recommendation_eligible'] is not False:
            raise ValueError('Changed or inappropriate composition packet')
        inputs = packet['inputs']
        if seal(inputs) != inputs or digest(inputs['request']) != inputs['request_id']:
            raise ValueError('Changed composition inputs')
        date.fromisoformat(inputs['evaluated_on'])
        if not re.fullmatch('[0-9a-f]{64}', packet['engine_id']):
            raise ValueError('Missing executable identity')
        kind = packet['kind']
        if kind == 'native_composition_projection':
            request, projection = inputs['request'], packet['projection']
            sections = [('Projection', projection)]
        elif kind == 'native_composition_paper':
            request, result = inputs['request']['projection'], packet['result']
            if result['recommendation_eligible'] is not False:
                raise ValueError('Paper result is not recommendation eligible')
            projection = result['before']
            sections = [('Before paper search', projection)]
            if result['after'] is not None:
                sections.append(('After hypothetical reallocation', result['after']))
        else:
            raise ValueError('Unsupported composition report packet')
        identity_basis = inputs.get('identity_basis')
        if identity_basis not in IDENTITY_BASES:
            raise ValueError('Report packet must state identity_basis as one of: ' + ', '.join(IDENTITY_BASES))
        if identity_basis in ('identifiers_only_v1', 'security_master_v1') and request['book'].get('estimated_identity_symbols'):
            raise ValueError('Identifier-only report contains estimated identities')
        if identity_basis == 'security_master_v1':
            from tools.facts.security_master import validate
            master = validate(inputs['security_master'])
            resolution = inputs['identity_resolution']
            if (seal(resolution) != resolution or resolution['kind'] != 'security_identity_resolution'
                    or resolution['schema_version'] != 1 or resolution['rules'] != 'security_master_v1'
                    or resolution['master_id'] != master['content_sha256']
                    or resolution['bundle_id'] != inputs['bundle_id']
                    or resolution['evaluated_on'] != inputs['evaluated_on']):
                raise ValueError('Changed security-master resolution')
        for _, view in sections:
            if (view['schema_version'] != 2 or view['composition_id'] != request['composition_id']
                    or view['target_fund'] != request['target_fund'] or view['target_basis'] != request['target_basis']):
                raise ValueError('Projection and input policy differ')
        lines = ['# Offline company-drift diagnostic', '',
            'No execution capability. Synthetic success is not financial-model validation.',
            ('Security-master exposure uses explicit dated issuer or ADR-underlying relationships.'
             if identity_basis == 'security_master_v1' else
             'CUSIP issuer/SEDOL groupings do not establish every ultimate-parent or ADR relationship.'),
            'Content hashes provide reproducibility, not signatures or independent source verification.', '',
            f"Evaluated on: {inputs['evaluated_on']} (not a current-freshness assertion)",
            f"Identity basis: {identity_basis}",
            f"Request: `{inputs['request_id']}`", f"Bundle: `{inputs['bundle_id']}`",
            f"Executable: `{packet['engine_id']}`", '']
        if kind == 'native_composition_paper':
            lines += [f"Paper status: **{result['status']}**", f"Model: {result['model']}",
                'Uncalibrated squared company-drift objective; not risk, return or welfare.',
                'Invented zero taxes/costs only; no lots or account-constraint model.',
                f"Candidates evaluated: {result['candidates_evaluated']}",
                f"Objective: {result['objective_before']} -> {result['objective_after']}"]
            lines += ['- ' + reason for reason in result['reasons']]
            if result['transfer']:
                change = result['transfer']
                lines += [f"Hypothetical marked-balance reallocation: {_money(change['value_usd'])} "
                          f"from {change['from_symbol']} to {change['to_symbol']}."]
            lines += ['']
        if identity_basis == 'security_master_v1':
            lines += [f"Security master: `{master['content_sha256']}`",
                      f"Identity exceptions: {len(resolution['exceptions'])}",
                      'Issuer and ADR relationships are explicit reference assertions; no automatic parent consolidation.', '']
        for title, view in sections:
            lines += _projection(title, view, limit) + ['']
        lines += ['## Source diagnostics', '',
            'Provider category percentages are not audited NAV or derivative delta allocations.',
            'Do not add overlapping underlying-fund views or infer cash from futures notionals.']
        for symbol, facts in sorted(request['book']['fund_coverage'].items()):
            lines += [f"- {symbol}: published stocks {_decimal(facts['published_equity_weight']) * 100}%; "
                      f"unweighted stock rows {facts['unweighted_equity_rows']}; "
                      f"published zero rows {facts['zero_weight_equity_rows']}."]
            for category, values in sorted(facts['reported_categories'].items()):
                lines += [f"  - {category}: {_decimal(values['reported_weight']) * 100}% reported; "
                          f"{values['unweighted_rows']} unweighted of {values['rows']} rows."]
        return '\n'.join(lines) + '\n'
    except (KeyError, TypeError, AttributeError, ArithmeticError) as exc:
        raise ValueError('Malformed composition report packet') from exc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path)
    parser.add_argument('--limit', type=int, default=20)
    args = parser.parse_args()
    print(render(json.loads(args.packet.read_text()), limit=args.limit), end='')


if __name__ == '__main__':
    main()
