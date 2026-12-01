"""Private history must never be discovered from the working directory."""
from pathlib import Path

import pytest

from src.planner.trade_history import load_normalized_sales


def test_cwd_history_is_not_discovered(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv('IBKR_TRANSITION_HISTORY', raising=False)
    decoy = tmp_path/'data/trade_history/normalized_sales.csv'
    decoy.parent.mkdir(parents=True)
    decoy.write_text('not selected\n')
    with pytest.raises(ValueError, match='IBKR_TRANSITION_HISTORY'):
        load_normalized_sales()
    with pytest.raises(ValueError, match='absolute'):
        load_normalized_sales(Path('data/trade_history/normalized_sales.csv'))


def test_explicit_missing_history_is_not_an_empty_record(tmp_path, monkeypatch):
    monkeypatch.setenv('IBKR_TRANSITION_HISTORY', str(tmp_path/'missing.csv'))
    with pytest.raises(FileNotFoundError):
        load_normalized_sales()


def test_explicit_invented_history(tmp_path, monkeypatch):
    path = tmp_path/'history.csv'
    path.write_text('symbol,sale_date,quantity,proceeds_usd,cost_usd,open_date,account,source_file\n'
                    'EXAMPLE,2026-01-15,2,50,40,2025-01-01,example,fixture\n')
    monkeypatch.setenv('IBKR_TRANSITION_HISTORY', str(path))
    sales = load_normalized_sales()
    assert len(sales) == 1
    assert sales[0].symbol == 'EXAMPLE'
    assert sales[0].proceeds_usd - sales[0].cost_usd == 10
