"""Installed integration must not discover private inputs from a checkout."""
from pathlib import Path
import pytest
from src.planner.runtime import location, state_dir, config_dir
from src.planner.merrillfront_tax import binary_path
from src.planner.merrillfront_facts import importer_path, read_native


def test_explicit_installed_dependencies_from_unrelated_cwd(tmp_path, monkeypatch):
    install = tmp_path/'software with spaces'
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv('MERRILLFRONT_APP_ROOT', str(install))
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR', str(install/'bin'))
    monkeypatch.delenv('MERRILLFRONT_TAX_BIN', raising=False)
    assert binary_path() == install/'bin/finplan-tax'
    assert importer_path() == install/'bin/mf-broker-import'
    with pytest.raises(ValueError, match='must contain mf-broker-import'):
        read_native('flex', 'check', tmp_path/'source.xml')
    inputs = tmp_path/'inputs'; inputs.mkdir()
    (inputs/'config.yaml').write_text('')
    monkeypatch.setenv('IBKR_TRANSITION_CONFIG',str(inputs/'config.yaml'))
    assert config_dir() == inputs


def test_no_default_inputs_or_sibling_installation(monkeypatch):
    for key in ('IBKR_TRANSITION_CONFIG','MERRILLFRONT_APP_ROOT','MERRILLFRONT_BIN_DIR','MERRILLFRONT_TAX_BIN'):
        monkeypatch.delenv(key,raising=False)
    for read in (config_dir, importer_path, binary_path):
        with pytest.raises(ValueError,match='absolute path'): read()


def test_state_cannot_write_to_software_or_symlink_alias(tmp_path,monkeypatch):
    import src.planner.runtime as runtime
    root=Path(runtime.__file__).resolve().parents[2]
    alias=tmp_path/'alias'; alias.symlink_to(root,target_is_directory=True)
    monkeypatch.setenv('IBKR_TRANSITION_STATE_DIR',str(alias/'cache'))
    with pytest.raises(ValueError,match='separate'): state_dir()
    monkeypatch.setenv('IBKR_TRANSITION_STATE_DIR',str(tmp_path/'state'))
    assert state_dir() == tmp_path/'state'


def test_broker_state_cannot_contain_shared_inputs_or_write_into_merrillfront(tmp_path, monkeypatch):
    software=tmp_path/'merrillfront'
    monkeypatch.setenv('MERRILLFRONT_APP_ROOT',str(software))
    monkeypatch.setenv('IBKR_TRANSITION_STATE_DIR',str(software/'cache'))
    with pytest.raises(ValueError,match='both installed'):state_dir()
    state=tmp_path/'state'
    monkeypatch.setenv('IBKR_TRANSITION_STATE_DIR',str(state))
    monkeypatch.setenv('MERRILLFRONT_PLAN',str(state/'plan.yaml'))
    with pytest.raises(ValueError,match='source inputs'):state_dir()
