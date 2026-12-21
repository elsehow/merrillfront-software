"""The policy adapter needs only the Python standard library and the native binary."""
from pathlib import Path
import subprocess
import sys

from src.planner.optimizer.native import binary_path


def test_native_request_does_not_load_the_planner_or_run_tax():
    program = """
import sys
sys.path.insert(0, sys.argv[1])
from planner.optimizer.native import invoke

try:
    invoke('review', dict(kind='unknown'))
except ValueError as error:
    assert 'Native review failed' in str(error)
else:
    raise AssertionError('the program accepted an unknown review')
assert {name for name in sys.modules if name.startswith('planner.')} == {
    'planner.optimizer', 'planner.optimizer.native',
}
"""
    subprocess.run(
        [sys.executable, "-IS", "-c", program, str(Path(__file__).resolve().parents[2] / "src")],
        env={"MERRILLFRONT_REBALANCE_BIN": str(binary_path())},
        check=True,
    )


def test_package_exports_and_command_survive_explicit_module_imports():
    import src.planner as planner
    from src.planner.cli import main
    from src.planner import optimizer

    for package in (planner, optimizer):
        for name in package.__all__:
            assert getattr(package, name) is not None
    assert planner.cli is main
    assert planner.TradePlan is optimizer.TradePlan


def test_optimizer_package_exports_only_the_rule_review_names():
    import pytest
    from src.planner import optimizer

    assert set(optimizer.__all__) == {
        'BuyOrder', 'BuyAction', 'SellAction', 'TradePlan', 'PostconditionViolation',
        'Violation', 'OptimizerInputs', 'CompositionPolicy',
    }
    from src.planner.optimizer.inputs import OptimizerInputs
    assert optimizer.OptimizerInputs is OptimizerInputs
    for name in ('compute_optimal_actions', 'ProblemData', 'OptLot', 'validate_plan', 'build_and_solve'):
        with pytest.raises(AttributeError):
            getattr(optimizer, name)


def test_native_binaries_name_only_the_rule_executable():
    from src.planner.optimizer.native import binaries, binary_path

    assert binaries() == (binary_path(),)
