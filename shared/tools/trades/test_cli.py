"""The CLI uses the same admission/confirmation boundary as the web worker."""
import json
from pathlib import Path
import pytest
from . import __main__ as cli


def test_prepare_does_not_start_a_search(monkeypatch, capsys):
    calls = []
    def prepare(plan, context, selection):
        calls.append((plan, context, selection))
        return {'attempt_id':'prepared', 'worlds_generated':0}
    monkeypatch.setattr(cli.native_coordinator, 'prepare', prepare)
    monkeypatch.setattr(cli.native_coordinator, 'run', lambda *a: pytest.fail('Preparation ran futures'))
    cli.main(['prepare','--plan','fixture.yaml','--context-id','context','--selection-id','selection'])
    assert calls == [(Path('fixture.yaml'),'context','selection')]
    assert json.loads(capsys.readouterr().out)['worlds_generated'] == 0


def test_run_preserves_native_rejection_and_does_not_write_success(tmp_path, monkeypatch):
    output = tmp_path/'result.json'
    def reject(plan, attempt):
        assert (plan, attempt) == (Path('fixture.yaml'), 'prepared')
        raise ValueError('Independent confirmation is missing')
    monkeypatch.setattr(cli.native_coordinator, 'run', reject)
    with pytest.raises(SystemExit) as error:
        cli.main(['run','--plan','fixture.yaml','--attempt-id','prepared','--output',str(output)])
    assert error.value.code == 2
    assert not output.exists()


def test_old_unbound_envelope_is_not_a_supported_command(monkeypatch):
    monkeypatch.setattr(cli.native_coordinator, 'run', lambda *a: pytest.fail('Unbound search started'))
    with pytest.raises(SystemExit) as error:
        cli.main(['--input','old-envelope.json','--plan','fixture.yaml','--output','unused.json'])
    assert error.value.code == 2
