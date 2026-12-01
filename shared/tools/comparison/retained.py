"""Read-only adapters for existing frozen native outcome exports."""
import json

from tools.experiments.concrete_rebalance import load_phase
from tools.experiments.goal_distributions import check_pair, load_sample, sha256
from .contract import DETAILS, digest, seal


def metadata(receipt,source_hash):
    return dict(engine=receipt['engine']['executable_sha256'],household=receipt['household']['inputs_sha256'],
                worlds=digest(dict(futures=receipt['futures'],worlds=receipt['compatibility']['worlds'])),
                scoring=digest(dict(scoring=receipt['scoring'],goals=receipt['compatibility']['goals'])),
                accounting=digest(dict(binding=receipt['binding'],policy=receipt['decision']['strategy'],params=receipt['decision']['params'])),
                decision=receipt['decision']['opening_trade']['intervention_sha256'],source=source_hash)


def native_packet(directory,arms,goals,context,gamma,rho):
    rows,_=load_phase(directory,arms,goals,gamma,rho)
    packet=dict(schema_version=1,kind='paired_plan_outcomes',sample_status='previously_examined',
                accounting=dict(numeraire='real_usd',discount_rate=rho,resource_definition='discounted_consumption_gifts_plus_post_tax_estate_v1',scope='frozen rent-reference continuation'),
                goals=[],arms=[])
    by_id={g['id']:g for g in context}
    receipt=json.loads((directory/f'scores.{arms[0]}.csv.provenance.json').read_text())
    for key in goals:
        packet['goals'].append(dict(id=key,label=by_id[key].get('label',key),score_definition=receipt['compatibility']['goals'][key],authored_context=by_id[key]))
    for arm in arms:
        receipt=json.loads((directory/f'scores.{arm}.csv.provenance.json').read_text())
        source_hash=digest(dict(native_jsonl=sha256(directory/'score.jsonl'),csv=sha256(directory/f'scores.{arm}.csv'),receipt=sha256(directory/f'scores.{arm}.csv.provenance.json')))
        paths=[dict(world_id=p['seed'],lifespan_months=int(p['lifespan']),spending_pv_usd=p['spending_pv'],estate_pv_usd=p['estate_pv'],
                    essential_shortfall_usd=p['essentials'],goal_scores=dict(zip(goals,p['scores'])),goal_funded_usd=dict(zip(goals,p['funded'])),
                    details={key:None for key in DETAILS}) for p in rows[arm]]
        packet['arms'].append(dict(id=arm,label=arm,provenance=metadata(receipt,source_hash),outcomes=paths))
    return seal(packet)


def legacy_packet(directory,arms):
    """CSV-only runs retain missing resources as null, never terminal wealth as R."""
    receipt=json.loads((directory/f'scores.{arms[0]}.csv.provenance.json').read_text())
    goals=sorted(receipt['compatibility']['goals'])
    samples={arm:load_sample(directory/f'scores.{arm}.csv',goals) for arm in arms}
    for s in samples.values():check_pair(s,samples[arms[0]])
    packet=dict(schema_version=1,kind='paired_plan_outcomes',sample_status='previously_examined',
                accounting=dict(numeraire='real_usd',discount_rate=receipt['decision']['params']['time_preference'],
                                resource_definition='discounted_consumption_gifts_plus_post_tax_estate_v1',scope='legacy CSV: spending and resource decomposition unavailable'),
                goals=[dict(id=g,label=g,score_definition=receipt['compatibility']['goals'][g]) for g in goals],arms=[])
    for arm,s in samples.items():
        paths=[dict(world_id=seed,lifespan_months=int(s.lifespans[i]),spending_pv_usd=None,estate_pv_usd=None,
                    essential_shortfall_usd=s.essentials[i],goal_scores=dict(zip(goals,s.vectors[i])),goal_funded_usd=None,details={k:None for k in DETAILS})
               for i,seed in enumerate(s.seeds)]
        packet['arms'].append(dict(id=arm,label=arm,provenance=metadata(s.receipt,sha256(directory/f'scores.{arm}.csv')),outcomes=paths))
    return seal(packet)
