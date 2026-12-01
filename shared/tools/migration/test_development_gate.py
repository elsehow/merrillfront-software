"""A failing stage must not hide the stages after it.

Fourteen status notes recorded that the gate "stops at pre-existing formatting
failures", so the tests behind the formatter were not run on those commits.
"""
import importlib.util
import os
from pathlib import Path
import sys

spec = importlib.util.spec_from_file_location('development_gate', Path(__file__).parents[1]/'development_gate.py')
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


def stage(tmp_path, name, status):
    script = f'import pathlib, sys; pathlib.Path({str(tmp_path/name)!r}).touch(); sys.exit({status})'
    return tmp_path, [sys.executable, '-c', script]


def test_every_stage_runs_and_each_failure_is_reported(tmp_path, capfd):
    stages = [stage(tmp_path, 'format', 1), stage(tmp_path, 'lint', 0), stage(tmp_path, 'tests', 1)]
    failed = gate.failed_stages(stages, dict(os.environ))
    assert sorted(path.name for path in tmp_path.iterdir()) == ['format', 'lint', 'tests']
    assert len(failed) == 2 and 'format' in failed[0] and 'tests' in failed[1]
    assert capfd.readouterr().err.count('FAILED:') == 2


def test_a_clean_run_reports_nothing(tmp_path):
    assert gate.failed_stages([stage(tmp_path, 'format', 0)], dict(os.environ)) == []


def test_every_tool_test_directory_is_a_separate_stage():
    owned = {path.parent.relative_to(gate.ROOT).parts[:2] for path in (gate.ROOT/'tools').rglob('test_*.py')}
    assert {'/'.join(parts) for parts in owned} == set(gate.TEST_DIRECTORIES)
    pytest_stages = [command[-1] for _, command in gate.commands(sys.executable) if 'pytest' in command]
    assert pytest_stages == list(gate.TEST_DIRECTORIES)


def test_no_household_broker_or_provider_setting_reaches_a_stage():
    inherited = dict(PATH='/usr/bin', HOME='/home/invented', MERRILLFRONT_MODE='private',
                     MERRILLFRONT_PLAN='/private/plan.yaml', IBKR_FLEX_TOKEN='invented-token',
                     LM_API_KEY='invented-key')
    env = gate.environment(sys.executable, inherited)
    assert env['MERRILLFRONT_MODE'] == 'demo' and env['MERRILLFRONT_APP_ROOT'] == str(gate.ROOT)
    assert not {'MERRILLFRONT_PLAN', 'IBKR_FLEX_TOKEN', 'LM_API_KEY'} & set(env)
    assert 'invented-token' not in env.values() and '/private/plan.yaml' not in env.values()
