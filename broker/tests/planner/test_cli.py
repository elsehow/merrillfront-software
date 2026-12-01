"""Tests for the portfolio CLI."""

import json
from pathlib import Path

import pytest
from click.testing import CliRunner

from src.planner.cli import main

FIXTURES = Path(__file__).parent / "fixtures"
POSITIONS = FIXTURES / "positions.csv"
REALIZED = FIXTURES / "realized.csv"


def test_load_shows_summary():
    """`portfolio load` prints portfolio summary lines."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "load",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])

    assert result.exit_code == 0, result.output
    assert "Portfolio loaded" in result.output
    assert "Total Value" in result.output
    assert "Cash" in result.output
    assert "Positions" in result.output


def test_load_json_output():
    """`portfolio --json load` prints JSON with expected keys."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "--json", "load",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])

    assert result.exit_code == 0, result.output
    data = json.loads(result.output)
    assert "export_date" in data
    assert "total_value" in data
    assert "cash" in data
    assert "lot_count" in data
    assert "symbols" in data
    assert isinstance(data["symbols"], list)


def test_query_all_lots():
    """`portfolio query` lists all lots with totals row."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "query",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0, result.output
    assert "SYMBOL" in result.output
    assert "TOTAL" in result.output


def test_query_losses_only_returns_losses():
    """`portfolio query losses` only returns lots with negative pnl."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "--json", "query", "losses",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0, result.output
    data = json.loads(result.output)
    assert isinstance(data, list)
    for row in data:
        assert row["unrealized_pnl"] < 0


def test_query_unknown_filter_errors():
    """Unknown filter name produces a non-zero exit code."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "query", "not_a_filter",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code != 0
    assert "Unknown filter" in result.output or "not_a_filter" in result.output


def test_query_symbol_filter():
    """`--symbol X` keeps only lots for that symbol."""
    runner = CliRunner()
    # Use whatever symbol exists in the fixture; we just check single-symbol output
    result = runner.invoke(main, [
        "--json", "query",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0
    all_lots = json.loads(result.output)
    if not all_lots:
        pytest.skip("Fixture has no lots")
    target_symbol = all_lots[0]["symbol"]

    result = runner.invoke(main, [
        "--json", "query",
        "--symbol", target_symbol,
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0, result.output
    rows = json.loads(result.output)
    assert all(r["symbol"] == target_symbol for r in rows)


def test_exposure_text_output():
    """`portfolio exposure` prints a header row and at least one asset class."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "exposure", "--target", "target",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0, result.output
    assert "ASSET CLASS" in result.output
    assert "CURRENT" in result.output
    assert "TARGET" in result.output


def test_exposure_json_output():
    """`portfolio --json exposure` returns current and target dicts."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "--json", "exposure", "--target", "target",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0, result.output
    data = json.loads(result.output)
    assert "current" in data
    assert "target" in data
    assert isinstance(data["current"], dict)


@pytest.mark.integration
def test_plan_runs_optimizer_text():
    """`portfolio plan` runs the optimizer and prints sells/buys or `No trades`."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "plan",
        "--target", "target",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0, result.output
    assert ("SELLS" in result.output) or ("BUYS" in result.output) or ("No trades" in result.output)


@pytest.mark.integration
def test_plan_json_has_solver_status():
    """`portfolio --json plan` returns solver_status + sells/buys arrays."""
    runner = CliRunner()
    result = runner.invoke(main, [
        "--json", "plan",
        "--target", "target",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
    ])
    assert result.exit_code == 0, result.output
    data = json.loads(result.output)
    assert "solver_status" in data
    assert "sells" in data
    assert "buys" in data
    assert isinstance(data["sells"], list)
    assert isinstance(data["buys"], list)


@pytest.mark.integration
def test_export_writes_csv(tmp_path):
    """`portfolio export --output X.csv` writes a CSV with IBKR header row."""
    out = tmp_path / "basket.csv"
    runner = CliRunner()
    result = runner.invoke(main, [
        "export",
        "--target", "target",
        "--positions", str(POSITIONS),
        "--realized", str(REALIZED),
        "--output", str(out),
    ])
    assert result.exit_code == 0, result.output

    if "No trades" in result.output:
        pytest.skip("Fixture portfolio is at target; no basket to write.")

    assert out.exists()
    text = out.read_text().splitlines()
    assert text[0] == "Action,Quantity,Symbol,SecType,Exchange,Currency,TimeInForce,OrderType,LmtPrice"
    # At least one trade row
    assert len(text) >= 2


def test_config_text_output():
    """`portfolio config` prints config dir, allocations, tax rates."""
    runner = CliRunner()
    result = runner.invoke(main, ["config"])
    assert result.exit_code == 0, result.output
    assert "Default allocation" in result.output
    assert "Tax rates" in result.output


def test_config_json_output():
    """`portfolio --json config` returns the expected keys."""
    runner = CliRunner()
    result = runner.invoke(main, ["--json", "config"])
    assert result.exit_code == 0, result.output
    data = json.loads(result.output)
    for key in ("config_dir", "default_allocation", "allocations", "eligible_funds", "tax_rates", "data_paths"):
        assert key in data
