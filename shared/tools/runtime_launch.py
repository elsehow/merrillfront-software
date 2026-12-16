"""Validate an explicit installation configuration for offline CLI work."""
import argparse
import json
import os
from pathlib import Path
import sys
import subprocess
import tomllib

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from tools.runtime import Locations, absolute


def native_binaries(root):
    files = tomllib.loads(Path(__file__).with_name('native-binaries.toml').read_text())
    for name, marker in files.items():
        if not marker or (root/marker).is_file():
            yield name


ALLOWED = {
    'MERRILLFRONT_APP_ROOT','MERRILLFRONT_BIN_DIR','MERRILLFRONT_PYTHON',
    'MERRILLFRONT_PLAN','MERRILLFRONT_STATE_DIR','MERRILLFRONT_MODE',
    'MERRILLFRONT_ENV_FILE','MERRILLFRONT_STRATEGY',
    'MERRILLFRONT_NATIVE_EVALUATION','MERRILLFRONT_NATIVE_SEARCH',
    'MERRILLFRONT_PLANNING_RECIPE','MERRILLFRONT_DESCENDANT_TEMPLATE',
    'MERRILLFRONT_POLICY_SPACE','MERRILLFRONT_LIFE_MODEL','MERRILLFRONT_CAPACITY_RECIPE','IBKR_TRANSITION_STATE_DIR',
    'MERRILLFRONT_FUND_SOURCES','MERRILLFRONT_EXPOSURE_POLICY',
    'MERRILLFRONT_PREVIEW_BIN','MERRILLFRONT_TAX_BIN',
    'MERRILLFRONT_MORTALITY_TABLE','MERRILLFRONT_DISABILITY_DIR','MERRILLFRONT_UNEMPLOYMENT_DIR',
    'MERRILLFRONT_SPENDING_CONFIG','MERRILLFRONT_BROKER_URL',
    'IBKR_TRANSITION_CONFIG','IBKR_TRANSITION_HISTORY','LM_MAPPING_PATH','LM_CAD_USD',
    'RAYON_NUM_THREADS','MERRILLFRONT_WORKERS',
    'IBKR_TRANSITION_APP_ROOT','IBKR_TRANSITION_PYTHON','IBKR_DEMO_OBSERVATIONS',
    'MERRILLFRONT_DEMO_SPENDING',
}


def configure(path, overrides=None, inherited=None):
    config=json.loads(path.read_text())
    if (set(config) != {'schema_version','environment'} or config['schema_version'] != 1
            or not isinstance(config['environment'],dict)
            or set(config['environment'])-ALLOWED
            or any(not isinstance(v,str) for v in config['environment'].values())):
        raise ValueError('Invalid runtime configuration; put credentials in a separate environment file')
    # Do not let an unrelated shell silently override another installation.
    inherited=os.environ if inherited is None else inherited
    selected_binaries = {'MERRILLFRONT_SOLVER_BIN', 'MERRILLFRONT_REBALANCE_BIN'}
    env={k:v for k,v in inherited.items() if k not in ALLOWED and k not in selected_binaries}
    env.update(config['environment']);env.update(overrides or {})
    locations=Locations.read(env)
    for name in native_binaries(locations.app_root):
        binary = locations.binaries / name
        if not binary.is_file() or not os.access(binary, os.X_OK):
            raise ValueError(f'Missing or non-executable installed binary: {name}')
    if locations.mode=='demo':
        if any(key in env for key in ('MERRILLFRONT_ENV_FILE','MERRILLFRONT_BROKER_URL')):
            raise ValueError('Demo cannot load credentials or connect to a live broker')
        # Only deliberate runtime settings and basic process settings survive.
        # This is not the OS confinement boundary, but prevents incidental token
        # inheritance from a shell used for private administration.
        env={k:v for k,v in env.items() if k in ALLOWED or k in ('PATH','LANG','LC_ALL','TMPDIR','TZ')}
        env['HOME']=str(locations.state/'worker-home')
        env['PYTHONDONTWRITEBYTECODE']='1'
        from tools.runtime import executable
        broker=absolute(env.get('IBKR_TRANSITION_APP_ROOT'),'IBKR_TRANSITION_APP_ROOT')
        if not (broker/'tools/offline_broker.py').is_file():
            raise ValueError('Installed offline broker adapter is missing')
        executable('IBKR_TRANSITION_PYTHON',env)
        profile=subprocess.run([str(locations.binaries/'finplan'),'runtime-info'],
            env=env,capture_output=True,text=True,check=True,timeout=10)
        data_profile=json.loads(profile.stdout)
        if (data_profile.get('synthetic_data') is not True
                or data_profile.get('synthetic_housing_data') is not True
                or data_profile.get('market_data_profile') != 'invented-development-observations-v2'
                or data_profile.get('disability_termination_profile') != 'invented-development-termination-v1'):
            raise ValueError('Demo requires the invented market and housing native build with independent disability observations')
    private_keys = ('MERRILLFRONT_ENV_FILE','MERRILLFRONT_NATIVE_EVALUATION',
        'MERRILLFRONT_NATIVE_SEARCH','MERRILLFRONT_PLANNING_RECIPE','MERRILLFRONT_CAPACITY_RECIPE',
        'MERRILLFRONT_LIFE_MODEL','MERRILLFRONT_POLICY_SPACE','MERRILLFRONT_SPENDING_CONFIG',
        'IBKR_TRANSITION_CONFIG','IBKR_TRANSITION_HISTORY','IBKR_DEMO_OBSERVATIONS','MERRILLFRONT_DEMO_SPENDING')
    for key in private_keys:
        if key in env:
            file=absolute(env[key],key)
            if not file.is_file(): raise ValueError(f'{key} does not name an existing file')
            if file.is_relative_to(locations.app_root) or file.is_relative_to(locations.state):
                raise ValueError(f'{key} must stay outside application resources and writable state')
    return locations,env


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config',type=Path,required=True)
    for name in ('plan','state-dir','app-root','bin-dir','python','env-file'):
        parser.add_argument('--'+name,type=Path)
    # Legacy scripts requested validation explicitly. It is now the only operation.
    parser.add_argument('--validate-only', action='store_true', help=argparse.SUPPRESS)
    args=parser.parse_args()
    overrides={f'MERRILLFRONT_{name.upper()}':str(getattr(args,name))
               for name in ('plan','state_dir','app_root','bin_dir','python','env_file')
               if getattr(args,name) is not None}
    locations,_=configure(args.config,overrides)
    print(json.dumps(dict(valid=True,mode=locations.mode,started=False)))


if __name__=='__main__':
    main()
