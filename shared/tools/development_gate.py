"""Pinned development checks using invented inputs, never private validation."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# One pytest process each, so a directory cannot pass only because an earlier
# one left its import path behind.
TEST_DIRECTORIES = ('tools/migration','tools/compute','tools/trades','tools/runs','tools/facts','tools/comparison','tools/experiments')


def commands(python):
    feature = ['--features', 'market/synthetic-data,home-cost/synthetic-data']
    return [
        (ROOT, ['cargo','fmt','--all','--check']),
        (ROOT, ['cargo','clippy','--locked','--workspace','--all-targets',*feature,'--','-D','warnings']),
        (ROOT, ['cargo','test','--locked','--workspace',*feature,'--','--test-threads=2']),
        (ROOT, ['cargo','build','--locked','-p','rebalance','--bin','finplan-rebalance',
                '-p','market','--features','market/synthetic-data']),
        (ROOT, ['cargo','build','--locked','-p','mf-broker-import','--bin','mf-broker-import',
                '-p','market','--features','market/synthetic-data']),
        *[(ROOT, ['cargo', 'test', '--locked', '--manifest-path', f'spec/{crate}/Cargo.toml'])
          for crate in ('rust', 'taxes')],
        *[(ROOT, [str(python),'-m','pytest','--import-mode=importlib','-q',directory]) for directory in TEST_DIRECTORIES],
    ]


def environment(python, inherited):
    """The stages' environment: no household, broker or provider setting survives."""
    env={k:v for k,v in inherited.items() if not k.startswith(('MERRILLFRONT_','IBKR_','LM_'))}
    env['PATH']=str(Path(python).absolute().parent)+os.pathsep+env.get('PATH',os.defpath)
    env.update(MERRILLFRONT_MODE='demo',MERRILLFRONT_APP_ROOT=str(ROOT),CARGO_BUILD_JOBS='2',CARGO_INCREMENTAL='0',
               MERRILLFRONT_BIN_DIR=str(ROOT/'target/debug'),
               RAYON_NUM_THREADS='2',RUST_TEST_THREADS='2',PYTHONDONTWRITEBYTECODE='1')
    # Exercise assertions while avoiding prohibitively slow unoptimized native
    # path evaluation. These settings also bound build memory and artifact size.
    env.update(CARGO_PROFILE_DEV_OPT_LEVEL='2',CARGO_PROFILE_TEST_OPT_LEVEL='2',
               CARGO_PROFILE_DEV_DEBUG='0',CARGO_PROFILE_TEST_DEBUG='0')
    if solver := inherited.get('MERRILLFRONT_SOLVER_BIN'):
        env['MERRILLFRONT_SOLVER_BIN'] = solver
    return env


def run(python):
    # These are installable development resources, never runtime input roots.
    # The reviewed clean export is a separate gate; this tripwire is intentionally
    # not an anonymity classifier for arbitrary source comments or fixtures.
    if (ROOT/'config/household.yaml').exists():
        raise ValueError('Run the development gate from the clean export, without private config/')
    env=environment(python, os.environ)
    with tempfile.TemporaryDirectory(prefix='merrillfront-development-') as temporary:
        env['MERRILLFRONT_STATE_DIR']=str(Path(temporary)/'state')
        stages = commands(python)
        if 'MERRILLFRONT_SOLVER_BIN' in env:
            stages.append((ROOT, ['cargo', 'test', '--locked', '-p', 'rebalance', '-p', 'market',
                                  '--features', 'market/synthetic-data', '--lib',
                                  'native_', '--', '--ignored']))
        return failed_stages(stages, env)


def failed_stages(stages, env):
    """Run every stage, so one failure cannot hide the results of the stages after it."""
    failed=[]
    for cwd, command in stages:
        print('Checking:', ' '.join(command),flush=True)
        if subprocess.run(command,cwd=cwd,env=env).returncode:
            failed.append(' '.join(command))
    for stage in failed:
        print('FAILED:', stage, file=sys.stderr, flush=True)
    return failed


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--python',type=Path,default=Path(sys.executable))
    args=parser.parse_args()
    sys.exit(1 if run(args.python.absolute()) else 0)
