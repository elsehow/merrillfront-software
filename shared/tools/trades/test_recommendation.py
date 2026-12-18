import json

from . import allocation, recommendation


def test_no_pointer_or_malformed_pointer_confers_no_publication(tmp_path, monkeypatch):
    monkeypatch.setattr(allocation, 'root', lambda _: tmp_path)
    context, saved = dict(id='context'), dict(context_id='context', selected=['a'])
    assert recommendation.current('plan', context, saved) is None
    for pointer in ({'receipt': 'not-a-digest.json'}, {'receipt': 'a'*64+'.json'}, {}):
        (tmp_path/'recommendation.json').write_text(json.dumps(pointer))
        assert recommendation.current('plan', context, saved) is None
    (tmp_path/'recommendation.json').write_text('not json')
    assert recommendation.current('plan', context, saved) is None
