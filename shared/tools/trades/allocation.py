"""One local Plan context and its allocation receipt.

No broker reports are rewritten. Native preview preparation marks only the
selected account; the same receipt binds selection, household facts and quotes.
"""
from __future__ import annotations
import contextlib
import datetime as dt
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))  # Support invocation as a script.
sys.path.insert(0, str(ROOT/'tools/runs'))
sys.path.insert(0, str(ROOT/'tools/facts'))
from tools import runtime, broker
import one_tool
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
    files=[runtime.private_file('MERRILLFRONT_POLICY_SPACE'), runtime.private_file('MERRILLFRONT_LIFE_MODEL'), runtime.private_file('MERRILLFRONT_PLANNING_RECIPE'), binary.resolve(), Path(__file__).resolve(), ROOT/'tools/runtime.py', ROOT/'tools/broker.py', ROOT/'tools/trades/identity.py', ROOT/'tools/runs/tpaw_preview.py',ROOT/'tools/runs/one_tool.py',
           ROOT/'tools/facts/opening.py',ROOT/'tools/facts/trade_snapshot.py',runtime.private_file('MERRILLFRONT_DESCENDANT_TEMPLATE')]
    evaluation=os.environ.get('MERRILLFRONT_NATIVE_EVALUATION')
    market = None
    market_sources = {}
    if evaluation:
        config=Path(evaluation).resolve()
        config_hash=one_tool.sha(config)
        files.append(config)
        files.extend((ROOT/'tools/runs').glob('native_*.py'))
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


def run_preview(plan, c, request):
    study=ensure_study(plan,c)
    args=[sys.executable,str(ROOT/'tools/runs/tpaw_preview.py'),'--study',str(study),'--bin',str(c['binary']),'--out',str(c['directory']/'cache')]
    if os.environ.get('MERRILLFRONT_NATIVE_EVALUATION'):
        args.extend(['--native-evaluation',os.environ['MERRILLFRONT_NATIVE_EVALUATION']])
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
    return result


def selection_id(saved):
    # Client timestamps order commands; only a changed choice revokes evidence.
    # The generation prevents leaving and returning to a selection from reviving
    # a receipt that was already revoked.
    return digest(dict(context_id=saved['context_id'],selected=sorted(saved['selected']),
                       generation=saved.get('generation',0)))


def selected_target(plan, c, saved):
    if saved['context_id']!=c['id']:
        raise ValueError('The Plan allocation is stale: household facts, holdings, quotes or engine changed. Refresh Plan and Optimize.')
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


def execute(plan, request):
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
    raise ValueError('Unsupported planning action')


if __name__=='__main__':
    try:
        print(json.dumps(execute(Path(sys.argv[1]),json.load(sys.stdin)),allow_nan=False))
    except Exception as error:
        print(str(error),file=sys.stderr);sys.exit(1)
