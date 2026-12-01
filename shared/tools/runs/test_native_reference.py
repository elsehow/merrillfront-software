import hashlib
import json

import pytest

from tools.runs.native_reference import retained, embedded, validate


def fixture(tmp_path):
    identity = 'a'*64
    # Transport fixture only. Numeric restoration is validated by native tests.
    raw = json.dumps(dict(binding=identity, months=[dict(source=0, data={})]))
    completed = dict(input_sha256=identity, observation_sha256=hashlib.sha256(raw.encode()).hexdigest(),
                     months=1, reference_worlds_generated=1, scoring_futures_used=False)
    artifact = dict(schema_version=1, kind='conditional_accounted_reference',
                    receipt=completed, observations_json=raw)
    path = tmp_path/'audit'/'accounted-references'/f'{identity}.json'
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps(artifact))
    return path, completed, artifact


def test_retains_exact_native_bytes_without_reencoding_or_claiming_adoption(tmp_path):
    path, completed, _ = fixture(tmp_path)
    result = retained(tmp_path, completed, required=True)
    assert result['path'] == str(path.resolve())
    assert result['input_sha256'] == completed['input_sha256']
    assert result['observation_sha256'] == completed['observation_sha256']
    assert set(result) == {'path', 'sha256', 'input_sha256', 'observation_sha256', 'months'}
    path.unlink()
    assert retained(tmp_path, completed) is None  # Old offline evidence remains readable.
    with pytest.raises(ValueError, match='observations are missing'):
        retained(tmp_path, completed, required=True)
    with pytest.raises(ValueError, match='requires its captured'):
        retained(tmp_path, None, required=True)


@pytest.mark.parametrize('change', ['observation', 'receipt', 'extra', 'horizon', 'binding'])
def test_changed_reference_is_rejected(tmp_path, change):
    path, completed, artifact = fixture(tmp_path)
    if change == 'observation':
        artifact['observations_json'] += ' '
    elif change == 'receipt':
        artifact['receipt'] = dict(completed, reference_worlds_generated=0)
    elif change == 'extra':
        artifact['adopted'] = True
    else:
        observations = json.loads(artifact['observations_json'])
        observations.update({'months':[]} if change == 'horizon' else {'binding':'b'*64})
        artifact['observations_json'] = json.dumps(observations)
        completed['observation_sha256'] = hashlib.sha256(artifact['observations_json'].encode()).hexdigest()
    path.write_text(json.dumps(artifact))
    with pytest.raises(ValueError, match='reference'):
        retained(tmp_path, completed, required=True)


def test_embedding_preserves_observation_bytes_and_is_independent_of_source_path(tmp_path):
    path,completed,artifact=fixture(tmp_path)
    descriptor=retained(tmp_path,completed,required=True)
    copied=embedded(descriptor)
    assert copied==artifact
    assert copied['observations_json']==artifact['observations_json']
    path.unlink()
    validate(copied,completed)


def test_embedding_rechecks_artifact_and_descriptor(tmp_path):
    path,completed,artifact=fixture(tmp_path)
    descriptor=retained(tmp_path,completed,required=True)
    with pytest.raises(ValueError,match='descriptor'):
        embedded(dict(descriptor,months=2))
    path.write_text(json.dumps(artifact)+' ')
    with pytest.raises(ValueError,match='artifact changed'):
        embedded(descriptor)
