"""Operational assembly of validated native batches, without new scoring logic.

Every native receipt must match the prebound full-study receipt except for the
declared subset of seeds and its retained CSV hash/statistic. The original native
adapter validates each batch; this joins its outcomes and records source hashes.
No synthetic native CSV or fake monolithic native receipt is manufactured.
"""
from copy import deepcopy
import json
from pathlib import Path

from tools.comparison import native, joint_native, study
from tools.comparison.contract import seal, validate, pair, digest


def compatible_receipt(actual, expected, *, single_opening=False):
    actual = deepcopy(actual)
    expected = deepcopy(expected)
    actual.pop('retained_scores', None)
    expected.pop('retained_scores', None)
    actual.pop('retained_trace', None)
    expected.pop('retained_trace', None)
    # The native adapter separately verifies both values against each batch's
    # complete roster, including the actual seed column of the retained CSV.
    for receipt in (actual, expected):
        if 'accounted_reference' in receipt:
            native.reference_completion(receipt)
            receipt.pop('accounted_reference')
        receipt['futures'].pop('seed_count')
        receipt['futures'].pop('seed_digest')
        opening = receipt['decision'].get('opening_trade')
        if opening is None:
            if single_opening:
                raise ValueError('single-basket trajectory requires an opening receipt')
            continue
        # A batch writes its own native CSV. The adapter separately checks its
        # content hash and the resource row's agreement with that exact receipt.
        csv_path = opening.pop('score_csv')
        name = 'scores.csv' if single_opening else f"scores.{opening['id']}.csv"
        if Path(csv_path).name != name:
            raise ValueError('unexpected native batch CSV name')
    if actual != expected:
        raise ValueError('batch receipt differs from original bound semantics')


def assemble(design, full_validation_rows, batches, *, joint=False):
    """batches is [(directory, ordered_world_ids), ...]; no partial analysis."""
    adapter = joint_native if joint else native
    template = adapter.template(full_validation_rows, design)
    full_receipts = {r['opening_trade']['id']: r['provenance'] for r in full_validation_rows}
    expected = design['world_ids']
    actual = [world for _, worlds in batches for world in worlds]
    if actual != expected or len(actual) != len(set(actual)):
        raise ValueError('batch roster must exactly partition original study order')
    result = deepcopy(template)
    sources = {arm['id']: [] for arm in result['arms']}
    for directory, worlds in batches:
        directory = Path(directory)
        shard_design = dict(design, world_ids=worlds)
        validation_rows = [json.loads(line) for line in (directory / 'validation.jsonl').read_text().splitlines()]
        shard_template = adapter.template(validation_rows, shard_design)
        for arm in shard_template['arms']:
            arm_id = arm['id']
            validation = next(r for r in validation_rows if r['opening_trade']['id'] == arm_id)
            compatible_receipt(validation['provenance'], full_receipts[arm_id])
            receipt = json.loads((directory / f'scores.{arm_id}.csv.provenance.json').read_text())
            compatible_receipt(receipt, full_receipts[arm_id])
            if 'retained_trace' in receipt:
                from .native_audit import sha
                trace = directory / 'audit' / f'trace.{arm_id}.csv'
                if sha(trace) != receipt['retained_trace']['sha256']:
                    raise ValueError('retained native trace changed')
        packet = adapter.export(directory, shard_design, shard_template)
        for destination in result['arms']:
            source = next(a for a in packet['arms'] if a['id'] == destination['id'])
            destination['outcomes'].extend(source['outcomes'])
            sources[destination['id']].append(dict(world_ids=worlds,
                packet_sha256=packet['content_sha256'],
                native_source_sha256=source['provenance']['source']))
    for arm in result['arms']:
        if [o['world_id'] for o in arm['outcomes']] != expected:
            raise ValueError('assembled outcomes do not exactly cover the study')
        arm['provenance']['source'] = digest(dict(
            method='validated_native_batch_concatenation_v1', batches=sources[arm['id']]))
    result = seal(result)
    validate(result)
    pair(result, design['reference'], design['candidate'])
    if study.headers(result) != study.headers(template):
        raise ValueError('assembly changed original bound identities')
    return result
