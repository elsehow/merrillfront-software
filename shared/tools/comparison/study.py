"""Frozen comparison design and producer-bound intake; never runs a simulator.

The producer must bind an outcome template before generating the study worlds.
This records that ordering locally, not an authenticated preregistration or a
proof of model correctness. The native adapter remains a separate prerequisite.
"""
import argparse
from copy import deepcopy
from datetime import datetime, timezone
import json
from pathlib import Path
import re

from .contract import digest, seal, validate
from .core import compare, validate_family
from tools.experiments.concrete_rebalance import verify_trade_pair
from tools.experiments.goal_distributions import sha256


def write(path, value):
    with Path(path).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n')


def now():
    return datetime.now(timezone.utc).isoformat()


def read_sealed(path):
    value = json.loads(Path(path).read_text())
    if seal(value) != value:
        raise ValueError('changed sealed artifact: ' + str(path))
    return value


def headers(packet):
    result = deepcopy(packet)
    result.pop('content_sha256', None)
    for arm in result['arms']:
        # Source identity binds the completed export, unavailable before a run.
        arm['provenance'].pop('source', None)
        arm['outcomes'] = []
    result['arms'].sort(key=lambda a: a['id'])
    return result


def freeze(output, request, families, prior_packets, world_ids, goals, scenario_inputs):
    """Freeze two baskets, all analysis families and a fixed sample size."""
    output = Path(output)
    basket = verify_trade_pair(request)
    arms = [basket['reference'], basket['candidate']]
    if (len(world_ids) < 2 or len(set(world_ids)) != len(world_ids)
            or any(type(s) is not int or not 0 <= s < 2**64 for s in world_ids)):
        raise ValueError('distinct uint64 study worlds required')
    if not families:
        raise ValueError('explicit preference families required')
    if (not scenario_inputs or any(not isinstance(k, str) or not k or
            not re.fullmatch('[0-9a-f]{64}', str(v)) for k, v in scenario_inputs.items())):
        raise ValueError('content-bound household and market inputs required')
    for name, family in families.items():
        if not re.fullmatch(r'[a-z][a-z0-9_]*', name):
            raise ValueError('invalid family name')
        validate_family(family)
    if sum(f['alpha'] for f in families.values()) > .05 + 1e-15:
        raise ValueError('allocate at most .05 across all declared families')
    if not prior_packets:
        raise ValueError('previously examined outcome inventory required')
    old_worlds = set()
    prior = []
    for packet in prior_packets:
        validate(packet)
        old_worlds.update(p['world_id'] for a in packet['arms'] for p in a['outcomes'])
        prior.append(packet['content_sha256'])
    if old_worlds.intersection(world_ids):
        raise ValueError('study reuses an inventoried world')
    if (not goals or len({g['id'] for g in goals}) != len(goals)
            or any(not g.get('label') or not g.get('score_definition') for g in goals)):
        raise ValueError('explicit goal identities and meanings required')
    request = deepcopy(request)
    request['candidates'] = [next(c for c in request['candidates'] if c['id'] == a) for a in arms]
    design = seal(dict(
        schema_version=1, kind='fixed_paired_comparison_design', created_at=now(),
        reference=arms[0], candidate=arms[1], request=request, basket=basket,
        families=families, world_ids=sorted(world_ids), goals=goals, scenario_inputs=scenario_inputs,
        required_strategy='conditional-plan', prior_packet_sha256=sorted(set(prior)),
        stop_rule='One complete fixed sample; no significance peeking, topping up, or arm selection.',
        sample_size_basis='Fixed compute budget, not a power guarantee for every preference.',
        freshness_scope='Disjoint from the supplied prior-packet inventory. Producer must reserve these worlds and exclude tuning/preflight runs.',
        inference_scope='Paired normal approximate fixed-probe intervals with total alpha <= .05 across declared families; continuous empirical bounds are not population confidence bands.',
        execution_authority=False,
    ))
    output.mkdir(parents=True, exist_ok=False)
    write(output / 'design.json', design)
    return design


def bind(output, template, producer):
    """Bind exact model/outcome semantics before the producer simulates worlds.

    The template is a sealed v1 outcome packet with empty outcomes. Producer
    evidence describes the validated native slice; this is not an eligibility
    override or a substitute for the native opening-trade gate.
    """
    output = Path(output)
    design = read_sealed(output / 'design.json')
    if (output / 'binding.json').exists() or (output / 'analysis').exists():
        raise ValueError('study already bound or analyzed')
    validate(template)
    if template['sample_status'] != 'fresh_fixed_design':
        raise ValueError('fresh fixed-design template required')
    if any(a['outcomes'] for a in template['arms']):
        raise ValueError('bind before generating outcomes')
    if {a['id'] for a in template['arms']} != {design['reference'], design['candidate']}:
        raise ValueError('template decisions differ from frozen comparison')
    if template['goals'] != design['goals']:
        raise ValueError('goal semantics differ from frozen design; create a new design')
    if producer.get('strategy') != design['required_strategy']:
        raise ValueError('unified conditional-plan producer required')
    if producer.get('request_sha256') != digest(design['request']):
        raise ValueError('producer does not bind the frozen baskets')
    if producer.get('world_ids_sha256') != digest(design['world_ids']):
        raise ValueError('producer does not bind the reserved study worlds')
    if producer.get('scenario_inputs_sha256') != digest(design['scenario_inputs']):
        raise ValueError('producer does not bind the frozen household/market inputs')
    if producer.get('opening_trade_comparison_supported') is not True:
        raise ValueError('native opening-trade capability remains unavailable')
    evidence = producer.get('validation_evidence', {})
    if (not evidence or any(not isinstance(k, str) or not k or
            not re.fullmatch('[0-9a-f]{64}', str(v)) for k, v in evidence.items())):
        raise ValueError('content-bound native validation evidence required')
    if not producer.get('accounting_scope') or producer['accounting_scope'] != template['accounting']['scope']:
        raise ValueError('producer accounting scope mismatch')
    if producer.get('engine_sha256') != template['arms'][0]['provenance']['engine']:
        raise ValueError('producer engine mismatch')
    # Validate shared identities even though the pre-run template has no rows.
    from .contract import pair
    pair(template, design['reference'], design['candidate'])
    binding = seal(dict(schema_version=1, kind='paired_comparison_binding', created_at=now(),
                        design_sha256=design['content_sha256'], expected_headers=headers(template),
                        producer=producer, execution_authority=False))
    write(output / 'binding.json', binding)
    return binding


def evaluate(output, packet):
    """Analyze exactly the prebound complete sample once; preserve all results."""
    output = Path(output)
    design = read_sealed(output / 'design.json')
    binding = read_sealed(output / 'binding.json')
    if binding['design_sha256'] != design['content_sha256']:
        raise ValueError('design changed after binding')
    validate(packet)
    if headers(packet) != binding['expected_headers']:
        raise ValueError('outcomes differ from prebound producer or semantics')
    for arm in packet['arms']:
        if sorted(p['world_id'] for p in arm['outcomes']) != design['world_ids']:
            raise ValueError('incomplete, extra, or substituted study worlds')
    # An exclusive analysis directory prevents repeat runs or silently replacing
    # an inconvenient answer. Failed validation above does not consume the run.
    analysis = output / 'analysis'
    analysis.mkdir(exist_ok=False)
    write(analysis / 'outcomes.json', packet)
    results = {name: compare(packet, design['reference'], design['candidate'], family)
               for name, family in design['families'].items()}
    report = dict(schema_version=1, design_sha256=design['content_sha256'],
                  binding_sha256=binding['content_sha256'], packet_sha256=packet['content_sha256'],
                  results=results, execution_authority=False,
                  interpretation='Conditional fresh-sample model comparison; not validation of preferences, the simulator, rare-event risk, or continuous-family population coverage.')
    write(analysis / 'results.json', report)
    write(analysis / 'manifest.json', {p.name: sha256(p) for p in sorted(analysis.iterdir()) if p.is_file()})
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    create = sub.add_parser('freeze')
    for name in ('request', 'families', 'goals', 'worlds', 'scenario-inputs', 'output'):
        create.add_argument('--' + name, required=True, type=Path)
    create.add_argument('--prior', required=True, action='append', type=Path)
    link = sub.add_parser('bind')
    for name in ('study', 'template', 'producer'):
        link.add_argument('--' + name, required=True, type=Path)
    analyze = sub.add_parser('evaluate')
    for name in ('study', 'outcomes'):
        analyze.add_argument('--' + name, required=True, type=Path)
    args = parser.parse_args()
    def read(path):
        return json.loads(path.read_text())
    if args.command == 'freeze':
        result = freeze(args.output, read(args.request), read(args.families),
                        [read(p) for p in args.prior], read(args.worlds), read(args.goals), read(args.scenario_inputs))
        print(result['content_sha256'])
    elif args.command == 'bind':
        result = bind(args.study, read(args.template), read(args.producer))
        print(result['content_sha256'])
    else:
        result = evaluate(args.study, read(args.outcomes))
        print(json.dumps({k: v['status'] for k, v in result['results'].items()}))


if __name__ == '__main__':
    main()
