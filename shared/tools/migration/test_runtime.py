import os
from pathlib import Path
import pytest
from tools.runtime import Locations, required_path, state_dir


def environment(tmp_path):
    app=tmp_path/'read only software'; (app/'tools').mkdir(parents=True)
    (app/'tools/runtime.py').write_text('')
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


def test_virtualenv_interpreter_symlink_is_preserved(tmp_path):
    from tools.runtime import executable
    env=environment(tmp_path)
    interpreter=tmp_path/'venv/bin/python';interpreter.parent.mkdir(parents=True)
    interpreter.symlink_to(os.sys.executable)
    env['MERRILLFRONT_PYTHON']=str(interpreter)
    assert executable('MERRILLFRONT_PYTHON',env)==interpreter
    assert Locations.read(env).python==interpreter


def test_an_undeclared_mode_is_private_and_a_misspelled_one_is_refused():
    from tools.runtime import mode, stated_mode
    assert (mode({}), stated_mode({})) == ('private', None)
    assert mode({'MERRILLFRONT_MODE': 'demo'}) == stated_mode({'MERRILLFRONT_MODE': 'demo'}) == 'demo'
    for misspelled in ('Demo', 'demo ', '', 'production'):
        with pytest.raises(ValueError, match='must be private or demo'):
            mode({'MERRILLFRONT_MODE': misspelled})
        with pytest.raises(ValueError, match='must be private or demo'):
            stated_mode({'MERRILLFRONT_MODE': misspelled})
