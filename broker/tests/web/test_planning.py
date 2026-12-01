from urllib.error import URLError

from web import create_app
from web.routes import planning


def test_retired_preview_never_contacts_a_private_service(monkeypatch):
    def forbidden(*args, **kwargs):
        raise AssertionError('retired preview reached the network')
    monkeypatch.setattr(planning, 'urlopen', forbidden)
    client = create_app().test_client()
    for body in [None, {}, {'selected': ['invented']}, {'host': 'elsewhere'}]:
        assert client.post('/api/planning/preview', json=body).status_code == 410


def test_spending_transport_requires_explicit_private_loopback(monkeypatch):
    import pytest
    monkeypatch.delenv('MERRILLFRONT_API_URL', raising=False)
    monkeypatch.setenv('MERRILLFRONT_MODE', 'private')
    with pytest.raises(ValueError, match='explicit loopback'):
        planning.upstream('spending')
    monkeypatch.setenv('MERRILLFRONT_API_URL', 'http://127.0.0.1:9999')
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    with pytest.raises(ValueError, match='disabled'):
        planning.upstream('spending')


def test_mapping_conflict_does_not_overwrite_merrillfront(monkeypatch):
    calls = []
    def upstream(path, body=None):
        calls.append(body)
        return {'Food':'essential'}
    monkeypatch.setattr(planning, 'upstream', upstream)
    response = create_app().test_client().put('/api/planning/mapping', json={
        'base':{}, 'mapping':{'Food':{'goal':'luxe'}}})
    assert response.status_code == 409
    assert calls == [None]


def test_mapping_updates_same_source_and_preserves_income(monkeypatch):
    original = {'Salary':{'income':'example_salary'}, 'Food':'essential'}
    updated = {**original, 'Food':{'goal':'luxe'}}
    calls = []
    def upstream(path, body=None):
        calls.append((path,body))
        return original if body is None else {'ok':True}
    monkeypatch.setattr(planning, 'upstream', upstream)
    response = create_app().test_client().put('/api/planning/mapping', json={'base':original,'mapping':updated})
    assert response.status_code == 200
    assert calls[-1] == ('lm-mapping', updated)
    assert response.json == updated


def test_mapping_and_spending_errors_are_visible(monkeypatch):
    monkeypatch.setattr(planning, 'upstream', lambda *a: (_ for _ in ()).throw(URLError('unavailable')))
    client = create_app().test_client()
    assert client.get('/api/planning/spending').status_code == 503
    assert client.put('/api/planning/mapping', json={'base':{},'mapping':{'Food':['bad']}}).status_code == 400

