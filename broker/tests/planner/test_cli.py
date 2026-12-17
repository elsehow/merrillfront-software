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


@pytest.mark.parametrize('outcome', [
    'accepted', 'exact', 'short', 'spread-short', 'unsettled', 'missing', 'refused', 'changed',
])
def test_order_export_requires_native_checks_of_the_actual_stages(tmp_path, monkeypatch, outcome):
    from datetime import date
    from decimal import Decimal as D
    from types import SimpleNamespace as Record
    from zipfile import ZipFile
    from importlib import import_module
    from src.planner import pretrade
    cli = import_module('src.planner.cli')
    from src.planner.optimizer.trade_plan import BuyAction, SellAction, TradePlan
    from src.planner.optimizer.types import BuyOrder

    today = date.today()
    when = today.isoformat()
    lot = Record(symbol='OLD', lot_id='first', open_date=today, holding_period_date=today,
                 quantity=D(10), cost_basis=D(120), market_value=D(100))
    balances = (('USD', D(100)),)
    settled = {
        'unsettled': (),
        'exact': (('USD', D('50')),),
        'spread-short': (('USD', D('50')),),
        'short': (('USD', D('49.99')), ('CAD', D('1000'))),
    }.get(outcome, balances)
    funded = outcome not in ('unsettled', 'short', 'spread-short')
    cash = Record(usd_balance=D(100), balances=balances, settled_balances=settled)
    portfolio = Record(price_as_of=when, export_date=today, cash=cash, lots=[lot], data_warnings=())
    cfg = Record(default_allocation='target', allocations={'target': {}},
                 facts=Record(account='test', plan_path=tmp_path / 'plan.yaml'),
                 min_cash_reserve=D(5), min_commission=D(1), commission_per_share=D('.01'),
                 estimated_spread_pct=D('.01') if outcome == 'spread-short' else D(0),
                 buy_limit_buffer=D('.01'))
    plan = TradePlan((SellAction('OLD', 'US', 50., -10., 0, 'sell', 5.),),
                     (BuyAction('NEW', 'US', 40., quantity=2),), {}, 0, 0, 0, 10, 0, 2, 'optimal',
                     source_revision='a'*64, tax_scenarios={'test': True})
    orders = [BuyOrder('NEW', 'US', 2, D(21 if outcome == 'changed' else 20), D(22), D(44), when)]
    model = Record(fx=1.2, ca_gain_per_lot=[-24.])
    monkeypatch.delenv('IBKR_REBALANCE_WORKSPACE', raising=False)

    def load_export(positions, realized, *, evidence_path):
        assert (positions, realized) == (POSITIONS, REALIZED)
        assert evidence_path is None
        return portfolio

    monkeypatch.setattr(cli, 'load_portfolio', load_export)
    monkeypatch.setattr(cli, 'load_config', lambda _: cfg)
    monkeypatch.setattr(cli, 'load_symbol_mapping', lambda _: {})
    monkeypatch.setattr(cli, 'load_equivalents', lambda _: None)
    monkeypatch.setattr(cli, '_selected_or_finalized', lambda *_: (plan, orders, model))

    evidence = tmp_path / 'opening.json'
    calls = []
    def native(request, path, accounting):
        assert path == cfg.facts.plan_path and accounting == evidence
        assert request['account'] == 'test' and request['as_of'] == when
        stages = {row['id']: row for row in request['candidates']}
        assert stages['sales']['sales'] == [{'lot': 0, 'fraction': .5}]
        assert stages['sales']['buys'] == []
        assert stages['sales']['fees_usd'] == (1.5 if outcome == 'spread-short' else 1)
        if not funded:
            assert list(stages) == ['sales']
        else:
            assert stages['purchases']['sales'] == []
            assert stages['purchases']['buys'] == [dict(symbol='NEW', quantity=2, value_usd=44.)]
            assert stages['combined']['fees_usd'] == 2
        calls.append(request)
        return dict(all_execution_feasible=outcome != 'refused', execution_authority=False,
                    candidates=[dict(id='sales', status='refused', error='native refusal')]
                    if outcome == 'refused' else [])

    monkeypatch.setattr(pretrade, '_native', native)
    args = ['--config-dir', str(tmp_path), 'export', '--positions', str(POSITIONS),
            '--realized', str(REALIZED), '--output', str(tmp_path / 'orders.csv')]
    if outcome != 'missing':
        args.extend(['--pretrade-accounting', str(evidence)])
    result = CliRunner().invoke(main, args)
    bundle = tmp_path / 'orders.zip'
    if outcome in ('missing', 'refused', 'changed'):
        assert result.exit_code == 1 and 'Orders blocked by native' in result.output, result.exception
        assert bool(calls) == (outcome == 'refused')
        assert not bundle.exists()
        return
    assert result.exit_code == 0 and len(calls) == 1, (result.exception, result.output)
    with ZipFile(bundle) as archive:
        assert b'SELL,5.0,OLD,STK,SMART,USD,DAY,LMT,9.90' in archive.read('sells.csv')
        assert (b'BUY,2,NEW' in archive.read('buys-from-current-usd-only.csv')) == funded
        assert json.loads(archive.read('opening-trades.json')) == calls[0]
        assert json.loads(archive.read('pretrade.json'))['execution_authority'] is False
        assert archive.read('review.json') == (tmp_path / 'orders.review.json').read_bytes()


def test_staged_order_export_rounds_decimal_sell_marks():
    from src.planner.optimizer.native import invoke

    terms = invoke('export_order_terms', dict(sales={
        'DOWN': dict(value='50.025', shares='5'),
        'UP': dict(value='50.075', shares='5'),
    }))
    assert terms['sale_limits'] == {'DOWN': '10.00', 'UP': '10.02'}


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
