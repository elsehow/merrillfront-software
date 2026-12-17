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

assert invoke('review', dict(kind='draw', requested=2, balances=[1, 4])) == ['1', '1']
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
