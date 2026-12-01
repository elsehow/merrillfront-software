"""Offline exact-identifier audit of two dated Vanguard holdings exports.

Produces evidence, not a modified provider download or issuer assertions.
Reported display values retain their precision; blanks never imply zero.
"""
import argparse
from collections import defaultdict
from datetime import date, datetime
from decimal import Decimal, InvalidOperation
import hashlib
import json
from pathlib import Path
import re

from tools.comparison.contract import seal


def displayed_dollars(value):
    if value in (None, ''):
        return None
    if not isinstance(value, str) or not re.fullmatch(r'\$(?:0|[1-9]\d*|[1-9]\d{0,2}(?:,\d{3})+)(?:\.\d{1,6})?', value):
        raise ValueError('Unsupported displayed dollar value')
    amount = Decimal(value[1:].replace(',', ''))
    if amount > Decimal('1e15'):
        raise ValueError('Reported dollar value exceeds bounds')
    return dict(value=str(amount), display_quantum=str(Decimal(1).scaleb(amount.as_tuple().exponent)),
                source_text=value)


def _ids(row):
    result = {}
    for key in ('cusip', 'sedol', 'isin'):
        value = row.get(key)
        if value in ('', None):
            continue
        if not isinstance(value, str) or value != value.strip():
            raise ValueError('Identifiers must be unmodified text')
        result[key] = value
    return result


def compare(primary_raw, supplement_raw, *, primary_sha256, supplement_sha256):
    """Require pinned bytes, equal dates, unique agreeing strong IDs and values.

    Quantities corroborate the match where both sources publish them. Rounded
    dollar comparisons are source-consistency checks, not portfolio accounting.
    A successful row is not permission to merge companies or infer ADR issuers.
    """
    for raw, expected in ((primary_raw, primary_sha256), (supplement_raw, supplement_sha256)):
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError('Retained source hash mismatch')
    primary = json.loads(primary_raw, parse_float=Decimal)
    supplement = json.loads(supplement_raw, parse_float=Decimal)['holdingDetails']
    stamp = date.fromisoformat(primary['latestEffectiveDate']).isoformat()
    if datetime.strptime(supplement['asOfDate'], '%m/%d/%Y').date().isoformat() != stamp:
        raise ValueError('Holdings dates differ')
    left, right = primary[stamp]['equity'], supplement['equityHoldings']
    if not left or not right or max(len(left), len(right)) > 100_000:
        raise ValueError('Empty or oversized holdings source')
    index = defaultdict(set)
    for i, row in enumerate(right):
        for key, value in _ids(row).items():
            index[key, value].add(i)
    audit = []
    for i, row in enumerate(left):
        ids = _ids(row)
        sets = [index[key, value] for key, value in ids.items()]
        matches = set.intersection(*sets) if sets else set()
        item = dict(primary_index=i, identifiers=ids, name=row.get('holdingName'),
                    status='missing_or_ambiguous_identifiers')
        if len(matches) == 1:
            j = next(iter(matches)); other = right[j]
            observed = _ids(other)
            value = displayed_dollars(other.get('marketValueBaseCurrency'))
            item.update(supplement_index=j, supplement_identifiers=observed,
                        security_type=other.get('securityType'), reported_value=value,
                        status='corroborated')
            # Preserve every supplied identifier, including ones the other source lacks.
            if any(observed.get(key) != val for key, val in ids.items()):
                item['status'] = 'identifier_conflict'
            if row.get('marketValue') not in ('', None) and value is not None:
                try:
                    precise = Decimal(str(row['marketValue']))
                except InvalidOperation as error:
                    raise ValueError('Invalid primary market value') from error
                if not precise.is_finite() or precise < 0:
                    raise ValueError('Invalid primary market value')
                if abs(precise - Decimal(value['value'])) > Decimal(value['display_quantum']) / 2:
                    item['status'] = 'market_value_conflict'
            a, b = row.get('quantity'), other.get('shareQuantity')
            item['source_quantities'] = dict(primary=None if a is None else str(a),
                                             supplement=None if b is None else str(b))
            if a not in ('', None) and b not in ('', None):
                try:
                    quantities = [Decimal(str(a)), Decimal(str(b).replace(',', ''))]
                except InvalidOperation as error:
                    raise ValueError('Invalid source quantity') from error
                if not all(q.is_finite() for q in quantities):
                    raise ValueError('Invalid source quantity')
                quantum = Decimal(1).scaleb(quantities[1].as_tuple().exponent)
                item['quantity_display_quantum'] = str(quantum)
                if abs(quantities[0] - quantities[1]) > quantum / 2:
                    item['status'] = 'quantity_conflict'
            item['primary_value_missing'] = row.get('marketValue') in ('', None)
        audit.append(item)
    # A many-to-one join is not a validated bridge, even with matching identifiers.
    uses = defaultdict(list)
    for item in audit:
        if 'supplement_index' in item:
            uses[item['supplement_index']].append(item)
    for items in uses.values():
        if len(items) > 1:
            for item in items:
                item['status'] = 'duplicate_primary_identity'
    counts = {status: sum(r['status'] == status for r in audit) for status in sorted({r['status'] for r in audit})}
    return seal(dict(kind='vanguard_dated_export_bridge', schema_version=1, as_of=stamp,
        primary_sha256=primary_sha256, supplement_sha256=supplement_sha256,
        primary_rows=len(left), supplement_rows=len(right), counts=counts, rows=audit,
        unused_supplement_indices=sorted(set(range(len(right))) - set(uses)),
        issuer_assertions_created=False, provider_bytes_modified=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('primary', 'supplement', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('primary-sha256', 'supplement-sha256'):
        parser.add_argument('--' + name, required=True)
    args = parser.parse_args()
    result = compare(args.primary.read_bytes(), args.supplement.read_bytes(),
                     primary_sha256=args.primary_sha256, supplement_sha256=args.supplement_sha256)
    with args.output.open('x') as stream:
        stream.write(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps(result['counts'], sort_keys=True))


if __name__ == '__main__':
    main()
