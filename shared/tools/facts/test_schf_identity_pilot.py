"""Invented security-link evidence; no network and no actual portfolio data."""
from copy import deepcopy
import hashlib
import json

import pytest

from tools.comparison.contract import digest
from tools.facts.schf_identity_pilot import analyze, followup_queries, public_securities, read_captures


def fixture():
    row = dict(row_id='invented-row', metadata=dict(name='Invented Example', ticker='EXAMPLE'),
        weight_decimal='0.5', resolver_status='estimated_ticker_country', candidates=[dict(reference_id='ref-a')])
    identifiers = {'invented-row': dict(figi='BBG000000001', exchange='XZZZ')}
    references = {'ref-a': dict(company='legacy:example', metadata=dict(sedol='0000001', ticker='EXAMPLE', name='Invented Example'))}
    return row, identifiers, references


def answer(figi='BBG000000001', share='BBG000000011', **kwargs):
    return dict(figi=figi, shareClassFIGI=share, marketSector='Equity', name='Invented Example', ticker='EXAMPLE', **kwargs)


def record(rows):
    return dict(answer=dict(data=rows), capture='0000')


def test_exact_identifier_link_has_separate_historical_and_issuer_limits():
    row, identifiers, references = fixture()
    cache = {digest(dict(idType='ID_SEDOL', idValue='0000001')): record([answer()])}
    result = analyze([row], identifiers, references, cache)[0]
    assert result['status'] == 'exact_figi_link'
    assert result['matches'][0]['basis'] == 'exact_figi'
    assert result['historical_applicability_verified'] is False
    assert result['issuer_relationship_verified'] is False
    assert followup_queries([result])['queries'] == []


def test_share_class_link_requires_exact_source_figi_lookup():
    row, identifiers, references = fixture()
    cache = {digest(dict(idType='ID_SEDOL', idValue='0000001')): record([answer(figi='BBG000000002')])}
    assert analyze([row], identifiers, references, cache)[0]['status'] == 'no_identifier_link'
    source_query = digest(dict(idType='ID_BB_GLOBAL', idValue='BBG000000001'))
    cache[source_query] = record([answer()])
    assert analyze([row], identifiers, references, cache)[0]['status'] == 'share_class_link'
    cache[source_query] = record([answer(figi='BBG000000003')])
    assert analyze([row], identifiers, references, cache)[0]['status'] == 'no_identifier_link'


def test_ambiguous_classes_and_reference_groups_never_pick_first():
    row, identifiers, references = fixture()
    query = digest(dict(idType='ID_SEDOL', idValue='0000001'))
    cache = {query: record([answer(), answer(figi='BBG000000002', share='BBG000000099')])}
    assert analyze([row], identifiers, references, cache)[0]['status'] == 'reference_lookup_exception'
    cache[query] = record([answer()])
    references['ref-b'] = dict(company='legacy:different', metadata=dict(sedol='0000002'))
    row['candidates'].append(dict(reference_id='ref-b'))
    cache[digest(dict(idType='ID_SEDOL', idValue='0000002'))] = record([answer()])
    assert analyze([row], identifiers, references, cache)[0]['status'] == 'conflicting_reference_groups'


def test_public_names_only_generate_candidates_and_weights_do_not_change_links():
    row, identifiers, references = fixture()
    row['candidates'] = []
    cache = {digest(dict(idType='ID_BB_GLOBAL', idValue='BBG000000001')): record([answer()])}
    result = analyze([row], identifiers, references, cache)[0]
    assert result['status'] == 'candidate_queries_incomplete'
    assert result['matches'] == []
    cache[digest(dict(idType='ID_SEDOL', idValue='0000001'))] = record([answer()])
    first = analyze([row], identifiers, references, cache)[0]
    changed = dict(row, weight_decimal='0.7')
    second = analyze([changed], identifiers, references, cache)[0]
    assert first['matches'] == second['matches'] and second['status'] == 'exact_figi_link'


def test_ticker_separator_candidate_is_not_an_identity_decision():
    row, identifiers, references = fixture()
    row['candidates'] = []
    row['metadata']['ticker'] = 'EXAMPLE B'
    references['ref-a']['metadata']['ticker'] = 'EXAMPLEB'
    result = analyze([row], identifiers, references, {})[0]
    assert result['status'] == 'candidate_queries_incomplete' and result['matches'] == []
    cache = {digest(dict(idType='ID_SEDOL', idValue='0000001')): record([answer(figi='BBG000000002')])}
    assert analyze([row], identifiers, references, cache)[0]['status'] == 'no_identifier_link'


@pytest.mark.parametrize('entry', [None, {'answer': {'error': 'No match'}},
    record([answer(share=['BBG000000011'])]), record([dict(answer(), name=123)]),
    record([dict(answer(), marketSector='Govt')])])
def test_bad_or_missing_public_results_stay_unresolved(entry):
    rows, issue = public_securities(entry)
    assert rows == [] and issue


def capture(folder, prefix, queries, answers, status=200):
    request = json.dumps(queries).encode(); response = json.dumps(answers).encode()
    (folder / f'{prefix}.request.json').write_bytes(request)
    (folder / f'{prefix}.response.json').write_bytes(response)
    receipt = dict(endpoint='https://api.openfigi.com/v3/mapping', status=status, failure=None,
        observed_at='2026-10-28T12:00:00+00:00', request_sha256=hashlib.sha256(request).hexdigest(),
        response_sha256=hashlib.sha256(response).hexdigest())
    (folder / f'{prefix}.receipt.json').write_text(json.dumps(receipt))


def test_capture_integrity_alignment_and_conflicting_repeats(tmp_path):
    query = dict(idType='ID_SEDOL', idValue='0000001')
    capture(tmp_path, '0000', [query], [dict(data=[answer()])])
    first, _, _ = read_captures(tmp_path)
    assert public_securities(first[digest(query)])[1] is None
    capture(tmp_path, '0001', [query], [dict(data=[answer(figi='BBG000000002')])])
    second, observations, _ = read_captures(tmp_path)
    assert public_securities(second[digest(query)])[1] == 'provider_no_usable_result'
    assert len(observations[digest(query)]) == 2
    (tmp_path / '0000.response.json').write_text('changed')
    with pytest.raises(ValueError, match='Changed public capture'):
        read_captures(tmp_path)


def test_http_failure_and_wrong_job_count_not_used(tmp_path):
    query = dict(idType='ID_SEDOL', idValue='0000001')
    capture(tmp_path, '0000', [query], [dict(data=[answer()])], status=429)
    assert read_captures(tmp_path)[0] == {}
    capture(tmp_path, '0001', [query], [])
    with pytest.raises(ValueError, match='Misaligned'):
        read_captures(tmp_path)
