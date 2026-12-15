import os
from pathlib import Path
import pytest
from tools.runtime import Locations, required_path, state_dir


def environment(tmp_path):
    app=tmp_path/'read only software'; (app/'tools/trades').mkdir(parents=True)
    (app/'tools/trades/allocation.py').write_text('')
    inputs=tmp_path/'private inputs'; inputs.mkdir(); (inputs/'plan.yaml').write_text('invented')
    binaries=app/'bin'; binaries.mkdir()
    for name in ('finplan', 'finplan-tax', 'finplan-tpaw-preview'):
        (binaries/name).symlink_to(os.sys.executable)
    return dict(MERRILLFRONT_APP_ROOT=str(app), MERRILLFRONT_PLAN=str(inputs/'plan.yaml'),
                MERRILLFRONT_STATE_DIR=str(tmp_path/'state'), MERRILLFRONT_BIN_DIR=str(binaries),
                MERRILLFRONT_PYTHON=str(Path(os.sys.executable).resolve()))


def test_unrelated_cwd_readonly_software_and_spaces(tmp_path,monkeypatch):
    env=environment(tmp_path); root=Path(env['MERRILLFRONT_APP_ROOT']); root.chmod(0o500)
    monkeypatch.chdir(tmp_path.parent)
    try:
        config=Locations.read(env)
        assert config.plan.read_text()=='invented'
        assert not config.state.exists()  # validation is read-only
    finally: root.chmod(0o700)


@pytest.mark.parametrize('key',['MERRILLFRONT_APP_ROOT','MERRILLFRONT_PLAN','MERRILLFRONT_STATE_DIR','MERRILLFRONT_BIN_DIR','MERRILLFRONT_PYTHON'])
def test_missing_or_relative_never_finds_checkout(tmp_path,key):
    env=environment(tmp_path); env.pop(key)
    with pytest.raises(ValueError,match=key): Locations.read(env)
    env[key]='relative/path'
    with pytest.raises(ValueError,match=key): Locations.read(env)


def test_reject_state_or_input_in_installation_including_symlinks(tmp_path):
    env=environment(tmp_path)
    env['MERRILLFRONT_STATE_DIR']=str(Path(env['MERRILLFRONT_APP_ROOT'])/'data')
    with pytest.raises(ValueError,match='outside'): Locations.read(env)
    alias=tmp_path/'alias';alias.symlink_to(env['MERRILLFRONT_APP_ROOT'],target_is_directory=True)
    env['MERRILLFRONT_STATE_DIR']=str(alias/'cache')
    with pytest.raises(ValueError,match='outside'): Locations.read(env)


def test_state_never_defaults_to_checkout(monkeypatch):
    monkeypatch.delenv('MERRILLFRONT_STATE_DIR',raising=False)
    with pytest.raises(ValueError,match='MERRILLFRONT_STATE_DIR'): state_dir()


def test_demo_cannot_access_real_broker(monkeypatch):
    from tools.runtime import broker_url
    monkeypatch.setenv('MERRILLFRONT_MODE','demo')
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL','http://127.0.0.1:5050')
    with pytest.raises(ValueError,match='disabled'): broker_url('/api/optimizer/allocation-snapshot')


@pytest.mark.parametrize('url',['https://remote.example','http://localhost:5050','http://127.0.0.1:5050/other','http://user:pass@127.0.0.1:5050'])
def test_broker_endpoint_rejects_remote_or_ambiguous_targets(monkeypatch,url):
    from tools.runtime import broker_url
    monkeypatch.setenv('MERRILLFRONT_MODE','private')
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL',url)
    with pytest.raises(ValueError,match='loopback'): broker_url('/api/optimizer/allocation-snapshot')


@pytest.mark.parametrize("name", ["finplan", "finplan-tax", "finplan-tpaw-preview"])
def test_launcher_requires_installed_commands(tmp_path, name):
    from tools.runtime_launch import configure
    import json
    env = environment(tmp_path)
    binary = Path(env['MERRILLFRONT_BIN_DIR']) / name
    binary.unlink()
    config = tmp_path / 'runtime.json'
    config.write_text(json.dumps(dict(schema_version=1, environment=env)))
    with pytest.raises(ValueError, match=name):
        configure(config, inherited={})
    binary.write_text('non-executable')
    with pytest.raises(ValueError, match=name):
        configure(config, inherited={})


def test_launcher_never_inherits_another_installation(tmp_path):
    from tools.runtime_launch import configure
    import json
    env=environment(tmp_path)
    config=tmp_path/'runtime.json';config.write_text(json.dumps(dict(schema_version=1,environment=env)))
    locations,child=configure(config,inherited=dict(MERRILLFRONT_PLAN='/another/household.yaml',PATH='/usr/bin',
        MERRILLFRONT_REBALANCE_BIN='/other/planner', MERRILLFRONT_SOLVER_BIN='/other/solver'))
    assert 'MERRILLFRONT_REBALANCE_BIN' not in child and 'MERRILLFRONT_SOLVER_BIN' not in child
    assert str(locations.plan)==env['MERRILLFRONT_PLAN']
    assert child['PATH']=='/usr/bin'
    _,child=configure(config,{'MERRILLFRONT_STATE_DIR':str(tmp_path/'other state')},inherited={})
    assert child['MERRILLFRONT_STATE_DIR']==str(tmp_path/'other state')


def test_launcher_rejects_credentials_inside_installed_application(tmp_path):
    from tools.runtime_launch import configure
    import json
    env=environment(tmp_path)
    secret=Path(env['MERRILLFRONT_APP_ROOT'])/'credentials'
    secret.write_text('PLACEHOLDER=not-a-token')
    env['MERRILLFRONT_ENV_FILE']=str(secret)
    config=tmp_path/'runtime.json';config.write_text(json.dumps(dict(schema_version=1,environment=env)))
    with pytest.raises(ValueError,match='outside application'):configure(config,inherited={})


def test_virtualenv_interpreter_symlink_is_preserved(tmp_path):
    from tools.runtime import executable
    env=environment(tmp_path)
    interpreter=tmp_path/'venv/bin/python';interpreter.parent.mkdir(parents=True)
    interpreter.symlink_to(os.sys.executable)
    env['MERRILLFRONT_PYTHON']=str(interpreter)
    assert executable('MERRILLFRONT_PYTHON',env)==interpreter
    assert Locations.read(env).python==interpreter


def test_demo_launch_strips_inherited_credentials_and_rejects_live_endpoints(tmp_path,monkeypatch):
    from tools.runtime_launch import configure
    import json
    from types import SimpleNamespace
    env=environment(tmp_path)
    root=tmp_path/'broker';(root/'tools').mkdir(parents=True)
    (root/'tools/offline_broker.py').write_text('synthetic transport')
    env.update(MERRILLFRONT_MODE='demo',IBKR_TRANSITION_APP_ROOT=str(root),
        IBKR_TRANSITION_PYTHON=os.sys.executable)
    config=tmp_path/'runtime.json'
    config.write_text(json.dumps(dict(schema_version=1,environment=env)))
    monkeypatch.setattr('tools.runtime_launch.subprocess.run',lambda *a,**kw:
        SimpleNamespace(stdout=json.dumps(dict(synthetic_data=True, synthetic_housing_data=True,
            market_data_profile='invented-development-observations-v2',
            disability_termination_profile='invented-development-termination-v1'))))
    _,child=configure(config,inherited=dict(PRIVATE_TOKEN='must-not-leak',SSH_AUTH_SOCK='/private/socket',PATH='/usr/bin'))
    assert 'PRIVATE_TOKEN' not in child and 'SSH_AUTH_SOCK' not in child
    assert child['HOME']==str(tmp_path/'state/worker-home')
    env['MERRILLFRONT_BROKER_URL']='http://127.0.0.1:5050'
    config.write_text(json.dumps(dict(schema_version=1,environment=env)))
    with pytest.raises(ValueError,match='live broker'):configure(config,inherited={})


@pytest.mark.parametrize('profile', [
    {'synthetic_data': True, 'synthetic_housing_data': True,
     'market_data_profile': 'invented-development-observations-v2'},
    {'synthetic_data': True, 'synthetic_housing_data': True,
     'market_data_profile': 'invented-development-observations-v2',
     'disability_termination_profile': 'external-actuarial-table'},
    {'synthetic_data': True, 'synthetic_housing_data': True,
     'market_data_profile': 'invented-development-observations-v1'},
    {'synthetic_data': True},
    {'synthetic_data': True, 'synthetic_housing_data': False},
    {'synthetic_data': False, 'synthetic_housing_data': True},
])
def test_demo_rejects_mixed_or_older_native_data_profiles(tmp_path, monkeypatch, profile):
    from tools.runtime_launch import configure
    import json
    from types import SimpleNamespace
    env = environment(tmp_path)
    root = tmp_path/'broker'; (root/'tools').mkdir(parents=True)
    (root/'tools/offline_broker.py').write_text('synthetic transport')
    env.update(MERRILLFRONT_MODE='demo', IBKR_TRANSITION_APP_ROOT=str(root),
               IBKR_TRANSITION_PYTHON=os.sys.executable)
    config = tmp_path/'runtime.json'
    config.write_text(json.dumps(dict(schema_version=1, environment=env)))
    monkeypatch.setattr('tools.runtime_launch.subprocess.run', lambda *a, **kw:
                        SimpleNamespace(stdout=json.dumps(profile)))
    with pytest.raises(ValueError, match='market and housing'):
        configure(config, inherited={})


def test_calibration_uses_selected_engine_and_never_checkout(tmp_path,monkeypatch):
    import subprocess
    from types import SimpleNamespace
    from tools import runtime
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR',str(tmp_path/'chosen engine'))
    calls=[]
    def run(args,**kwargs):
        calls.append(args)
        assert kwargs['check'] and kwargs['timeout']==15
        return SimpleNamespace(stdout=b'# invented native calibration\n')
    monkeypatch.setattr(subprocess,'run',run)
    assert runtime.calibration()==b'# invented native calibration\n'
    assert calls==[[str(tmp_path/'chosen engine/finplan'),'export-calibration']]
    def fail(*args,**kwargs):
        raise subprocess.CalledProcessError(1,args[0])
    monkeypatch.setattr(subprocess,'run',fail)
    with pytest.raises(subprocess.CalledProcessError):runtime.calibration()


def test_an_undeclared_mode_is_private_and_a_misspelled_one_is_refused():
    from tools.runtime import mode, stated_mode
    assert (mode({}), stated_mode({})) == ('private', None)
    assert mode({'MERRILLFRONT_MODE': 'demo'}) == stated_mode({'MERRILLFRONT_MODE': 'demo'}) == 'demo'
    for misspelled in ('Demo', 'demo ', '', 'production'):
        with pytest.raises(ValueError, match='must be private or demo'):
            mode({'MERRILLFRONT_MODE': misspelled})
        with pytest.raises(ValueError, match='must be private or demo'):
            stated_mode({'MERRILLFRONT_MODE': misspelled})


def test_a_misspelled_mode_is_reported_as_such_before_any_transport_is_chosen(monkeypatch):
    from tools import broker
    monkeypatch.setenv('MERRILLFRONT_MODE', 'Demo')
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL', 'http://127.0.0.1:5050')
    with pytest.raises(ValueError, match='must be private or demo'):
        broker.request('/api/optimizer/allocation-snapshot')


@pytest.mark.parametrize('flags', [[], ['--validate-only']])
def test_runtime_cli_only_validates(tmp_path, monkeypatch, capsys, flags):
    import json
    from tools import runtime_launch

    env = environment(tmp_path)
    config = tmp_path/'runtime.json'
    config.write_text(json.dumps(dict(schema_version=1, environment=env)))
    monkeypatch.setattr(os.sys, 'argv', ['runtime_launch.py', '--config', str(config), *flags])
    runtime_launch.main()
    assert json.loads(capsys.readouterr().out) == dict(valid=True, mode='private', started=False)
    assert not Path(env['MERRILLFRONT_STATE_DIR']).exists()
