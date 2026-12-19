"""Installed integration must not discover private inputs from a checkout."""
import pytest
from src.planner.runtime import location, config_dir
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
