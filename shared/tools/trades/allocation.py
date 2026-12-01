"""One local Plan/Check context and its executable allocation receipt.

No broker reports are rewritten. Native preview preparation marks only the
selected account; the same receipt binds selection, household facts and quotes.
"""
from __future__ import annotations
import contextlib
import copy
import datetime as dt
import fcntl
import hashlib
import io
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))  # The webserver invokes this file as a script.
sys.path.insert(0, str(ROOT/'tools/runs'))
sys.path.insert(0, str(ROOT/'tools/facts'))
from tools import runtime, broker
import one_tool
import tpaw_preview
from trade_snapshot import input_revision, prepare as opening_snapshot
from tools.trades.identity import digest


def atomic(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=path.parent, delete=False) as f:
        json.dump(value, f, allow_nan=False)
        temporary = Path(f.name)
    temporary.replace(path)


def root(plan):
    return runtime.state_dir()/'planning'/hashlib.sha256(str(Path(plan).resolve()).encode()).hexdigest()[:16]


def broker_snapshot():
    try:
        return broker.request('/api/optimizer/allocation-snapshot', timeout=90)
    except Exception as e:
        raise ValueError('The current IBKR snapshot is unavailable. Start ibkr-transition and retry.') from e


def context(plan, snapshot=None):
    plan=Path(plan).resolve()
    snapshot=broker_snapshot() if snapshot is None else snapshot
    source=input_revision(plan)
    if snapshot.get('source_inputs_sha256') != source:
        raise ValueError('Plan and IBKR use different household inputs. Refresh both before recommending trades.')
    binary=runtime.binary('finplan')
    files=[runtime.private_file('MERRILLFRONT_POLICY_SPACE'), runtime.private_file('MERRILLFRONT_LIFE_MODEL'), runtime.private_file('MERRILLFRONT_PLANNING_RECIPE'), binary.resolve(), Path(__file__).resolve(), ROOT/'tools/runtime.py', ROOT/'tools/broker.py', ROOT/'tools/trades/joint.py', ROOT/'tools/trades/identity.py', ROOT/'tools/runs/tpaw_preview.py',ROOT/'tools/runs/one_tool.py',
           ROOT/'tools/facts/opening.py',ROOT/'tools/facts/trade_snapshot.py',runtime.private_file('MERRILLFRONT_DESCENDANT_TEMPLATE')]
    evaluation=os.environ.get('MERRILLFRONT_NATIVE_EVALUATION')
    market = None
    market_sources = {}
    if evaluation:
        config=Path(evaluation).resolve()
        config_hash=one_tool.sha(config)
        files.extend([config,ROOT/'tools/runs/native_check.py',ROOT/'tools/runs/native_policy_cache.py',
                      ROOT/'tools/experiments/goal_distributions.py'])
        files.extend((ROOT/'tools/trades').glob('native_*.py'))
        files.extend((ROOT/'tools/comparison').glob('*.py'))
        settings=json.loads(config.read_text())['settings']
        files.extend(Path(settings[k]).resolve() for k in ('lifecycle_template','security_risk') if settings[k])
        if settings.get('market_inputs') is not None:
            from tools.trades import native_market
            market=native_market.inspect(binary,settings['market_inputs'])
            market_sources=native_market.files(market)
            files.extend(Path(path) for path in market_sources)
    def label(path):
        return str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
    identity=dict(source_inputs_sha256=source, snapshot=snapshot,
        engine_inputs={label(p):one_tool.sha(p) for p in files})
    if evaluation and identity['engine_inputs'][label(config)] != config_hash:
        raise ValueError('Native evaluation configuration changed during context preparation')
    if any(identity['engine_inputs'][label(Path(path))] != expected for path,expected in market_sources.items()):
        raise ValueError('Native market sources changed during context preparation')
    if market is not None:
        identity['market_inputs']=market
    return dict(id=digest(identity), identity=identity, snapshot=snapshot, binary=binary, directory=root(plan)/digest(identity))


def validate_policy_inputs(result, c):
    if (result.get('kind') != 'conditional_fork_inputs' or result.get('schema_version') != 1
            or result.get('context_id') != c['id']
            or type(result.get('worlds_generated')) is not int or result['worlds_generated'] != 0
            or result.get('recommendation_eligible') is not False):
        raise ValueError('The native planning inputs are stale or have unsupported authority')
    return result


def load_policy_inputs(c):
    """Native declarations use their input catalogue, not preview outcomes."""
    directory = c.get('directory')
    path = None if directory is None else directory/'planning-inputs.json'
    if path is None or not path.exists():
        raise ValueError('Prepare the native planning inputs before exporting a policy')
    return validate_policy_inputs(json.loads(path.read_text()), c)


def ensure_policy_inputs(plan, c):
    """Prepare native fork inputs without a prerequisite preview simulation."""
    c['directory'].mkdir(parents=True, exist_ok=True)
    with (c['directory']/'context.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        path = c['directory']/'planning-inputs.json'
        if path.exists():
            return load_policy_inputs(c)
        result = run_preview(plan, c, dict(planning_inputs=True))
        validate_policy_inputs(result, c)
        atomic(path, result)
        return result


def ensure_study(plan, c):
    directory=c['directory']; directory.mkdir(parents=True, exist_ok=True)
    study=directory/'study'
    if not study.exists():
        with tempfile.TemporaryDirectory(dir=directory) as temporary:
            base=Path(temporary)
            staged=opening_snapshot(Path(plan),c['snapshot']['valuation']['account'],c['snapshot']['as_of'],base/'opening')
            recipe=runtime.private_file('MERRILLFRONT_PLANNING_RECIPE')
            with contextlib.redirect_stdout(io.StringIO()):
                one_tool.prepare(SimpleNamespace(plan=Path(staged['plan']),out=base/'study',recipe=recipe,source_revision=c['id']))
            manifest=json.loads((base/'study/manifest.json').read_text())
            atomic(base/'study/account-valuation.json',c['snapshot']['valuation'])
            manifest['files']['account-valuation.json']=one_tool.sha(base/'study/account-valuation.json')
            atomic(base/'study/manifest.json',manifest)
            (base/'study').rename(study)
    return study


def run_preview(plan, c, request, *, recommendation=None, allow_compute=False):
    if type(allow_compute) is not bool or (allow_compute and recommendation is None):
        raise ValueError('Native Check calculation requires an explicit published recommendation')
    study=ensure_study(plan,c)
    args=[sys.executable,str(ROOT/'tools/runs/tpaw_preview.py'),'--study',str(study),'--bin',str(c['binary']),'--out',str(c['directory']/'cache')]
    if os.environ.get('MERRILLFRONT_NATIVE_EVALUATION'):
        args.extend(['--native-evaluation',os.environ['MERRILLFRONT_NATIVE_EVALUATION']])
    if recommendation is not None:
        if not os.environ.get('MERRILLFRONT_NATIVE_EVALUATION'):
            raise ValueError('The published basket requires native Check evaluation')
        args.extend(['--recommendation',str(root(plan)/'recommendations'/(recommendation['content_sha256']+'.json'))])
        if allow_compute:
            args.append('--compute-native')
    proc=subprocess.run(args,
        input=json.dumps(request),capture_output=True,text=True,timeout=1800,
        env={**os.environ,'RAYON_NUM_THREADS':os.environ.get('RAYON_NUM_THREADS',str(min(6,os.cpu_count() or 1))),
             'MERRILLFRONT_WORKERS':os.environ.get('MERRILLFRONT_WORKERS','1')})
    if proc.returncode:
        raise ValueError('The local Plan/Check calculation failed: '+proc.stderr[-1200:])
    result=json.loads(proc.stdout)
    if context(plan)['id'] != c['id']:
        raise ValueError('Household inputs or quotes changed during calculation. Refresh Plan.')
    result['context_id']=c['id']
    if result.get('kind')=='conditional_check':
        from tools.comparison.contract import seal
        result=seal(result)
    return result


def target_at_share(plan, selected, snapshot, share):
    """Household-to-account arithmetic only; the caller owns decision evidence."""
    if (not selected or len(set(selected)) != len(selected)
            or not set(selected) <= set(plan['forks']['root']['lives'])):
        raise ValueError('Select at least one supported life path in Plan.')
    accounts=plan['accounts']; p=plan['portfolio']; mark=snapshot['valuation']
    account=next(a for a in accounts if a['name']==mark['account'])
    for key in ('equity_usd','bond_usd','cash_usd'):
        if abs(account[key]-mark[key])>.01: raise ValueError('Plan and broker valuations differ. Refresh Plan.')
    if abs(sum(a['balance_usd'] for a in accounts)-p['total_wealth_usd'])>.01 or abs(sum(a['equity_usd'] for a in accounts)-p['current_equity_usd'])>.01:
        raise ValueError('The Plan account balances do not reconcile.')
    other=p['current_equity_usd']-p['reserved_equity_usd']-account['equity_usd']
    stock=share/100*p['liquid_wealth_usd']-other
    total=account['balance_usd']; reserve=snapshot['cash_minimum_usd']; bond=total-reserve-stock
    if not all(math.isfinite(x) for x in (share,stock,bond,total,reserve)) or min(stock,bond,reserve)<0 or total<=reserve:
        raise ValueError('IBKR alone cannot reach Plan’s allocation with other accounts fixed and the cash minimum retained.')
    equity=snapshot['equity_weights']; weight=sum(equity.values())
    if weight<=0 or set(equity)!={'US','Developed_Intl','Emerging'} or any(v<0 for v in equity.values()):
        raise ValueError('The stock-region mix is incomplete.')
    weights={k:stock/total*v/weight for k,v in equity.items()}; weights['Bonds']=bond/total
    return dict(stock=stock,bond=bond,cash=reserve,total=total,stockPercent=100*stock/(total-reserve),
        bondPercent=100*bond/(total-reserve),cashToDeploy=mark['cash_usd']-reserve,delta=stock-mark['equity_usd'],
        household_stock_percent=share,weights=weights,selected=sorted(selected),context_id=plan['context_id'])


def declared_native_policy(plan, c, policy, *, evaluated=None, market_inputs=None):
    """Re-export an evaluated schedule without rerunning preview selection."""
    study = load_policy_inputs(c)
    policy_schedule(study, policy)
    return export_policy(plan, c, study, policy, evaluated=evaluated, market_inputs=market_inputs)


def export_policy(plan, c, study, policy, *, evaluated=None, market_inputs=None):
    from tools.trades import native_market
    native_market.validate(market_inputs, [] if evaluated is None else evaluated.values())
    native_market.files(market_inputs)
    market_seen = market_inputs is not None
    if study.get('relative_risk_aversion')!=tpaw_preview.risk_aversion():
        raise ValueError('Plan preferences changed. Refresh the study.')
    if evaluated is not None and set(evaluated) != set(policy['selected']):
        raise ValueError('Evaluated native policies must cover every selected life')
    exports=[]
    for life in policy['selected']:
        request=dict(native_policy=True,selected=[life],chain=policy['chains'][life])
        if policy.get('spending','planned_spending') != 'planned_spending':
            request['spending'] = policy['spending']
        if market_inputs is not None:
            request['market_inputs'] = market_inputs['manifest']['path']
        if evaluated is not None:
            spending=evaluated[life].get('spending','planned_spending')
            if spending != policy.get('spending','planned_spending'):
                raise ValueError('Evaluated spending differs from the declared schedule')
            request.update(spending=spending,accounted_reference=evaluated[life].get('accounted_reference',False))
            request['lot_selection'] = evaluated[life].get('accounting', {}).get('lot_selection', 'proportional')
        exported=run_preview(plan,c,request)
        if exported.get('recommendation_eligible') is not False or [p.get('life') for p in exported.get('policies',[])]!=[life]:
            raise ValueError('Native policy export does not match the selected life.')
        if evaluated is not None:
            actual_selection = exported['policies'][0]['params'].get('accounting', {}).get('lot_selection', 'proportional')
            if actual_selection != request['lot_selection']:
                raise ValueError('Native export differs from the evaluated lot-selection policy')
        actual_market = native_market.exported(exported)
        if market_seen and actual_market != market_inputs:
            raise ValueError('Native export differs from the evaluated market sources')
        market_inputs, market_seen = copy.deepcopy(actual_market), True
        native_market.files(market_inputs)
        if exported.get('bundle_sha256')!=study.get('bundle_sha256') or not exported.get('bundle_sha256'):
            raise ValueError('Native policy and Plan use different prepared inputs.')
        exports.append(exported)
    result=dict(schema_version=1,kind='selected_native_policy_inputs',context_id=c['id'],
                policy=policy,exports=exports,recommendation_eligible=False)
    result['handoff_id']=digest(result)
    return result


def policy_schedule(study, policy):
    """Verify a declared chain against household fork inputs, never outcome bands."""
    selected = policy.get('selected', [])
    if (policy.get('status') != 'complete' or policy.get('missing')
            or policy.get('context_id') != study['context_id']
            or policy.get('policy_id') != digest({k:v for k,v in policy.items() if k != 'policy_id'})
            or not selected or selected != sorted(set(selected))
            or not set(selected) <= set(study['forks']['root']['lives'])
            or set(policy.get('chains', {})) != set(selected)):
        raise ValueError('A complete current conditional policy is required')
    for life in selected:
        if len(policy['chains'][life]) != sum(life in f['lives'] for f in study['forks'].values()):
            raise ValueError('The policy must cover every declared personal-life fork')
    forks={f:None for f in study['forks']}
    ordered=sorted(forks,key=lambda f:len(tpaw_preview.fork_ancestors(study['forks'],f)))
    for fork in ordered:
        spec=study['forks'][fork]
        lives=sorted(set(spec['lives']) & set(selected))
        if not lives: continue
        ancestors=tpaw_preview.fork_ancestors(study['forks'],fork)
        segments=[policy['chains'][life][len(ancestors)] for life in lives]
        segment=segments[0]
        if (any(s!=segment for s in segments) or segment['life']!=spec['source']
                or segment['until_year']!=spec['year']):
            raise ValueError('Selected lives disagree before their shared fork')
        label=next((k for k,v in study['shares'].items() if abs(v/100-segment['held_stock'])<1e-12),None)
        if label is None: raise ValueError('The policy uses an undeclared allocation')
        share=study['shares'][label]
        previous=forks[ancestors[-1]]['share'] if ancestors else study['current_stock_percent']
        forks[fork]=dict(pick=label,share=share,previous=previous,
                         changed=abs(share-previous)>1e-9,forced=False)
    share_label = policy.get('root_share_label', policy['root_label'])
    if (share_label not in study['shares']
            or forks['root']['share'] != study['shares'][share_label]):
        raise ValueError('The policy root differs from its opening allocation')
    return forks


def policy_from_choices(study, selected, choices, *, template=None):
    """Declare a complete policy from fork choices, without preview outcomes.

    The key identifies the whole schedule, not just today's percentage. This
    constructs candidates only; the shared native evaluator owns their value.
    Personal-life forks still have one common action before they diverge.
    """
    selected = sorted(selected)
    if (not selected or len(set(selected)) != len(selected)
            or not set(selected) <= set(study['forks']['root']['lives'])):
        raise ValueError('Select at least one supported life path in Plan.')
    forks = study['forks']
    active = {f for f,spec in forks.items() if set(spec['lives']) & set(selected)}
    if set(choices) != active:
        raise ValueError('Policy choices must cover every selected fork exactly once')
    for fork in active:
        seen = set()
        current = fork
        while current is not None:
            if current not in active or current in seen:
                raise ValueError('The selected fork graph is disconnected or cyclic')
            seen.add(current)
            current = forks[current]['parent']
    if any(label not in study['shares'] or not math.isfinite(study['shares'][label])
           or not 0 <= study['shares'][label] <= 100 for label in choices.values()):
        raise ValueError('Policy choices must use declared stock percentages')
    ordered = sorted(active, key=lambda f:(len(tpaw_preview.fork_ancestors(forks,f)),f))
    chains = {life:[dict(life=forks[f]['source'],until_year=forks[f]['year'],
                        held_stock=study['shares'][choices[f]]/100)
                   for f in ordered if life in forks[f]['lives']] for life in selected}
    policy = dict(schema_version=1,context_id=study['context_id'],
        root_share_label=choices['root'],selected=selected,chains=chains,missing=[],status='complete',
        spending='planned_spending',family_inputs='staged_plan_lives',housing='adaptive_preview_ladder',
        allocation_after_chain='native_tpaw',relative_risk_aversion=study.get('relative_risk_aversion'),
        personal_life_probabilities=None)
    if template is not None:
        policy_schedule(study,template)
        if template['selected'] != selected:
            raise ValueError('The candidate template selects different personal lives')
        policy = {**copy.deepcopy(template), 'root_share_label':choices['root'], 'chains':chains}
        policy.pop('policy_id')
        policy.pop('root_label')
    policy['root_label'] = 'policy_' + digest(policy)
    policy['policy_id'] = digest(policy)
    policy_schedule(study,policy)
    return policy


def policy_neighbors(study, policy):
    """All single-fork grid moves; no outcome bands, ranking, or silent pruning.

    This is a proposal neighborhood, not a claim of global optimality. The
    search design must bind its budget/worlds and evaluate these declarations
    with the existing native comparator before selecting or publishing one.
    """
    schedule = policy_schedule(study,policy)
    choices = {fork:row['pick'] for fork,row in schedule.items() if row is not None}
    proposals = {policy['root_label']:copy.deepcopy(policy)}
    for fork in sorted(choices):
        for label,share in sorted(study['shares'].items()):
            if share == schedule[fork]['share']:
                continue
            declared = policy_from_choices(study,policy['selected'],{**choices,fork:label},template=policy)
            proposals[declared['root_label']] = declared
    return proposals


def native_receipt(study, selected, snapshot, policies, root_label, evidence):
    """Translate evaluated native policies into targets without preview ranking.

    The legacy wire field acceptable_allocations is retained for the broker
    proposal adapter; these are evaluated candidates, not a claim that each won.
    Native search/confirmation owns the chosen root and its authority.
    """
    candidates=[]
    for label, policy in sorted(policies.items()):
        schedule=policy_schedule(study,policy)
        if policy['selected']!=sorted(selected) or policy['root_label']!=label:
            raise ValueError('Evaluated policy roots differ from the selected lives')
        share=schedule['root']['share']
        item=dict(label=label,household_stock_percent=share,policy=policy)
        try:
            item.update(target=target_at_share(study,selected,snapshot,share),feasible=True)
        except ValueError as error:
            item.update(feasible=False,reason=str(error))
        candidates.append(item)
    chosen=next((c for c in candidates if c['label']==root_label),None)
    if chosen is None or not chosen['feasible']:
        raise ValueError('The native choice has no current executable allocation')
    choices=dict(context_id=study['context_id'],selected=sorted(selected),candidates=candidates,
                 status='native_evaluated_policy_candidates',selection_rule='native_household_resource_comparison',
                 evidence=evidence)
    choices['set_id']=digest(choices)
    result=dict(chosen['target'],acceptable_allocations=choices,reference_root=root_label)
    result['allocation_id']=digest(result)
    return result


def policy_projection(study, policy, *, native_outcomes):
    """Display the shared native schedule and outcomes; never choose a policy."""
    forks=policy_schedule(study,policy)
    if set(native_outcomes) != set(policy['selected']):
        raise ValueError('Native Plan evidence must cover every selected life')
    return dict(forks=forks,out=native_outcomes,context_id=study['context_id'],
                selected=policy['selected'],policy_id=policy['policy_id'])


def selection_id(saved):
    # Client timestamps order commands; only a changed choice revokes evidence.
    # The generation prevents leaving and returning to a selection from reviving
    # a recommendation that was already revoked.
    return digest(dict(context_id=saved['context_id'],selected=sorted(saved['selected']),
                       generation=saved.get('generation',0)))


def selected_target(plan, c, saved):
    if saved['context_id']!=c['id']:
        raise ValueError('The Plan allocation is stale: household facts, holdings, quotes or engine changed. Refresh Plan and Optimize.')
    from importlib import import_module
    published = import_module((__package__ or 'tools.trades')+'.recommendation').current(plan, c, saved)
    if published is not None:
        return dict(published['target'], recommendation_id=published['content_sha256'],
                    selection_id=selection_id(saved), conditional_policy=published['policy'],
                    policy_projection=published['policy_projection'])
    study=ensure_policy_inputs(plan,c)
    if not set(saved['selected'])<=set(study['lives']):
        raise ValueError('Selected lives are outside the native planning catalogue')
    return dict(kind='native_recommendation_pending',context_id=c['id'],
        selection_id=selection_id(saved),selected=saved['selected'],
        reason='Recommendation pending' if saved['selected'] else 'Select a life path in Plan',
        recommendation_eligible=False,execution_authority=False)


def active_target(plan, snapshot=None):
    c=context(plan,snapshot)
    return selected_target(plan,c,load_selection(plan,c))


def load_selection(plan, c):
    try: saved=json.loads((root(plan)/'selection.json').read_text())
    except (OSError,ValueError) as e: raise ValueError('Open Merrillfront Optimize to connect the current Plan allocation before requesting trades.') from e
    if saved.get('context_id') != c['id']:
        raise ValueError('The Plan allocation is stale: household facts, holdings, quotes or engine changed. Refresh Plan and Optimize.')
    return saved


def initial_search_reference(study, snapshot, saved):
    """Seed native search from holdings, without consulting preview outcomes.

    The current share must be present in the declared grid. Rounding to a
    different allocation would turn an unevaluated search seed into a mandate.
    Every declared alternative still enters the native neighborhood; no legacy
    goal band can exclude it.
    Future forks initially retain the same share until native search evaluates
    their alternatives. A published native policy supersedes this seed.
    """
    if saved['context_id'] != study['context_id']:
        raise ValueError('The selected lives use a different household context')
    selected = saved['selected']
    current = study['current_stock_percent']
    shares = study['shares']
    if (not shares or not math.isfinite(current) or not 0 <= current <= 100
            or any(not math.isfinite(v) or not 0 <= v <= 100 for v in shares.values())):
        raise ValueError('The current allocation and declared grid must be finite percentages')
    # This validation is structural and includes shared-fork nonanticipation.
    choices = {fork: next(iter(shares)) for fork,spec in study['forks'].items()
               if set(spec['lives']) & set(selected)}
    policy_from_choices(study, selected, choices)
    labels = sorted(label for label,value in shares.items() if abs(value-current) < 1e-9)
    if not labels:
        raise ValueError('The native search grid must retain the current allocation exactly')
    label = labels[0]
    target = target_at_share(study, selected, snapshot, shares[label])
    if abs(target['delta']) > .01:
        raise ValueError('The current allocation does not preserve the marked stock holdings')
    reference = policy_from_choices(study, selected, {fork:label for fork in choices})
    result = native_receipt(study, selected, snapshot, {reference['root_label']:reference},
        reference['root_label'], dict(kind='unevaluated_holdings_seed',
            current_stock_percent=current, rule='preserve_current_stock_share'))
    result['acceptable_allocations']['status'] = 'unevaluated_reference'
    result['acceptable_allocations']['selection_rule'] = 'preserve_current_stock_share'
    result['acceptable_allocations'].pop('set_id')
    result['acceptable_allocations']['set_id'] = digest(result['acceptable_allocations'])
    result.pop('allocation_id')
    result.update(conditional_policy=reference, selection_id=selection_id(saved))
    result['allocation_id'] = digest(result)
    return result


def proposal_target(plan, snapshot=None, *, mode='selected'):
    """Declare a search neighborhood without changing the active recommendation.

    Before native publication, holdings supply an unevaluated grid seed. Later
    searches start from the actual published continuation. Every single-fork
    grid move is declared; preview results are never consulted here.
    """
    if mode == 'selected':
        return active_target(plan, snapshot)
    if mode != 'policy_neighborhood':
        raise ValueError('Unsupported joint proposal mode')
    c = context(plan, snapshot)
    saved = load_selection(plan, c)
    study = ensure_policy_inputs(plan, c)
    from tools.trades import recommendation
    published = recommendation.current(plan, c, saved)
    active = (dict(published['target'], conditional_policy=published['policy'],
                   selection_id=selection_id(saved)) if published is not None
              else initial_search_reference(study, c['snapshot'], saved))
    return policy_search_receipt(study, c['snapshot'], active)


def policy_search_receipt(study, snapshot, active):
    """Pure declaration from the current complete policy and household inputs."""
    if active['context_id'] != study['context_id']:
        raise ValueError('The incumbent policy uses a different household context')
    reference = active.get('conditional_policy')
    if reference is None:
        matches = [row for row in active['acceptable_allocations']['candidates']
                   if (row['label'] == active['reference_root'] if 'reference_root' in active
                       else row['household_stock_percent'] == active['household_stock_percent'])]
        if len(matches) != 1:
            raise ValueError('The current allocation needs one complete reference policy')
        reference = matches[0]['policy']
    policies = policy_neighbors(study, reference)
    result = native_receipt(study, active['selected'], snapshot, policies,
        reference['root_label'], dict(reference_allocation_id=active['allocation_id']))
    choices = result['acceptable_allocations']
    choices.update(status='unevaluated_policy_neighborhood',
                   selection_rule='single_fork_grid_moves_then_native_comparison')
    choices.pop('set_id')
    choices['set_id'] = digest(choices)
    result.pop('allocation_id')
    result.update(proposal_mode='policy_neighborhood', selection_id=active['selection_id'],
        policy_search=dict(schema_version=1, neighborhood='all_single_fork_grid_moves',
            reference_root=reference['root_label'],
            opening_baskets='reference_family_and_challenger_baselines',
            refinement_rounds=1, refinement_candidates=4, global_optimum_claim=False))
    result['allocation_id'] = digest(result)
    return result


def execute(plan, request):
    if request['action']=='native-search-status':
        from importlib import import_module
        worker=import_module((__package__ or 'tools.trades')+'.native_worker')
        return worker.status(plan,request.get('job_id'))
    c=context(plan); action=request['action']
    if action=='identity': return dict(context_id=c['id'])
    if action=='planning-inputs':
        return ensure_policy_inputs(plan, c)
    if action=='forks':
        # Retained preview studies are historical evidence, never an alternate
        # production allocation engine when native configuration is absent.
        study = ensure_policy_inputs(plan,c)
        path = root(plan)/'selection.json'
        if not path.exists():
            return study
        saved = json.loads(path.read_text())
        selected = saved.get('selected')
        if (not isinstance(selected,list) or any(not isinstance(v,str) for v in selected)
                or len(set(selected)) != len(selected) or not isinstance(saved.get('context_id'),str)):
            raise ValueError('Saved Plan selection is invalid')
        return dict(study, saved_selection=dict(context_id=saved['context_id'],
                    selected=[v for v in selected if v in study['lives']]))
    if action=='active-target':
        return selected_target(plan,c,load_selection(plan,c))
    if request.get('context_id')!=c['id']:
        raise ValueError('The displayed Plan is stale. Refresh Plan before continuing.')
    if action=='native-search-start':
        from importlib import import_module
        worker=import_module((__package__ or 'tools.trades')+'.native_worker')
        return worker.start(plan,c['id'],request['selection_id'])
    if action in ('native-search-prepare','native-search-run'):
        from importlib import import_module
        coordinator=import_module((__package__ or 'tools.trades')+'.native_coordinator')
        if action=='native-search-prepare':
            return coordinator.prepare(plan,c['id'],request['selection_id'])
        return coordinator.run(plan,request['attempt_id'])
    if action=='joint-prepare':
        from importlib import import_module
        return import_module((__package__ or 'tools.trades')+'.joint').prepare_current(plan,c)
    if action=='joint-inputs':
        from importlib import import_module
        prepare=import_module((__package__ or 'tools.trades')+'.joint').prepare
        return prepare(plan,c,request['selected'],request['opening_request'],
                       request['arm_roots'],request['reference'],request['book_sha256'])
    if action=='target':
        directory=root(plan);directory.mkdir(parents=True,exist_ok=True)
        with (directory/'selection.lock').open('a') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            path=directory/'selection.json'
            previous=json.loads(path.read_text()) if path.exists() else {}
            version=request.get('selection_version',0)
            changed=(previous.get('context_id')!=c['id']
                     or sorted(previous.get('selected',[]))!=sorted(request['selected']))
            if version<previous.get('version',0) or (previous and version==previous.get('version',0) and changed):
                raise ValueError('A newer Plan selection is active. Refresh Optimize.')
            if context(plan)['id']!=c['id']: raise ValueError('Inputs changed while resolving the target. Refresh Plan.')
            # Persist even an empty/infeasible choice: old trades must not remain
            # eligible after the user removes their supporting life selection.
            saved=dict(context_id=c['id'],selected=sorted(request['selected']),version=version,
                       generation=previous.get('generation',0)+int(changed))
            atomic(path,saved)
            return selected_target(plan,c,saved)
    if action=='preview':
        from importlib import import_module
        recommendations = import_module((__package__ or 'tools.trades')+'.recommendation')
        saved_path = root(plan)/'selection.json'
        saved = json.loads(saved_path.read_text()) if saved_path.exists() else {}
        published = recommendations.current(plan,c,saved)
        if published is None:
            raise ValueError('Publish the shared native recommendation before evaluating Check')
        identity = None if published is None else published['content_sha256']
        if request.get('recommendation_id') != identity:
            raise ValueError('The shared recommendation changed. Refresh Plan and Check.')
        result = run_preview(plan,c,{k:v for k,v in request.items() if k not in ('action','context_id','recommendation_id','compute')},
                             recommendation=published, allow_compute=request.get('compute',False))
        # Re-read household identity as well as selection and publication.
        # The pre-calculation context cannot certify a result after inputs move.
        current_context = context(plan)
        if current_context['id'] != c['id']:
            raise ValueError('Household inputs changed during Check evaluation.')
        current_saved = json.loads(saved_path.read_text()) if saved_path.exists() else {}
        current = recommendations.current(plan,current_context,current_saved)
        if (None if current is None else current['content_sha256']) != identity:
            raise ValueError('The shared recommendation changed during Check evaluation.')
        if result.get('recommendation_id') != identity:
            raise ValueError('Check returned a different opening basket.')
        return result
    raise ValueError('Unsupported planning action')


if __name__=='__main__':
    try:
        print(json.dumps(execute(Path(sys.argv[1]),json.load(sys.stdin)),allow_nan=False))
    except Exception as error:
        print(str(error),file=sys.stderr);sys.exit(1)
