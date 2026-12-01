"""Invented identifiers and mapping captures only; no public data fixtures."""
from copy import deepcopy
import hashlib
import json
import zipfile

import pytest

from tools.comparison.contract import digest, seal
from tools.facts.security_master import Resolver
from tools.facts.security_master_gleif import candidates, current_registry, isin_candidate, query_plan, select_archive

DAY = '2026-10-28'
ISIN = isin_candidate('ZZ000000001')
FIGI = 'BBG000000001'
URI = 'https://mapping.gleif.org/api/v2/isin-lei/invented/download'
BASE = '000000000000000001'
LEI = BASE + str(98 - int(BASE + '00') % 97).zfill(2)


def mapping(tmp_path, lines=None, name='lei-isin-20261028T000000.csv'):
    path = tmp_path / 'mapping.zip'
    with zipfile.ZipFile(path, 'w') as z:
        z.writestr(name, 'LEI,ISIN\n' + (lines or f'{LEI},{ISIN}\n'))
    return select_archive(path, {ISIN}, source_uri=URI, as_of=DAY)


def capture(tmp_path, *, figi=FIGI, security_type='Common Stock', observed_on=DAY):
    folder = tmp_path / 'captures'; folder.mkdir(exist_ok=True)
    request = json.dumps([dict(idType='ID_ISIN', idValue=ISIN)]).encode()
    response = json.dumps([dict(data=[dict(figi=figi, marketSector='Equity', name='Invented Company',
        ticker='INVENTED', securityType=security_type, securityType2='Common Stock')])]).encode()
    (folder/'0000.request.json').write_bytes(request)
    (folder/'0000.response.json').write_bytes(response)
    (folder/'0000.receipt.json').write_text(json.dumps(dict(endpoint='https://api.openfigi.com/v3/mapping',
        status=200, failure=None, observed_at=observed_on+'T00:00:00+00:00',
        request_sha256=hashlib.sha256(request).hexdigest(), response_sha256=hashlib.sha256(response).hexdigest())))
    return folder


def test_exact_current_bridge_imports_issuer_but_does_not_backdate(tmp_path):
    subset = mapping(tmp_path); folder = capture(tmp_path)
    rows = {ISIN: [dict(row_id='invented-row', source_figi=FIGI)]}
    master, audit = current_registry(subset, rows, folder, evaluated_on=DAY)
    hit = Resolver(master, as_of=DAY, evaluated_on=DAY).resolve('schwab', dict(figi=FIGI))
    assert hit['status'] == 'resolved' and hit['company_id'] == 'company:lei:' + LEI
    assert Resolver(master, as_of='2026-10-26', evaluated_on=DAY).resolve('schwab', dict(figi=FIGI))['status'] == 'unresolved'
    assert current_registry(subset, rows, folder, evaluated_on=DAY, master=master)[0] == master
    assert audit['recommendation_eligible'] is False
    assert query_plan(subset)['queries'][0]['request']['idType'] == 'ID_ISIN'


@pytest.mark.parametrize('change,reason', [('figi','no_exact_source_figi'), ('adr','unsupported_instrument_or_adr'), ('date','current_identifier_capture_required')])
def test_candidate_names_types_and_old_captures_do_not_promote(tmp_path, change, reason):
    folder = capture(tmp_path, figi='BBG000000002' if change=='figi' else FIGI,
                     security_type='Depositary Receipt' if change=='adr' else 'Common Stock',
                     observed_on='2026-10-27' if change=='date' else DAY)
    master, audit = current_registry(mapping(tmp_path), {ISIN:[dict(row_id='r',source_figi=FIGI)]}, folder, evaluated_on=DAY)
    assert not master['assertions']
    assert audit['rows'][0]['status'] == reason


def test_archive_date_schema_checksum_and_duplicate_issuer_conflicts(tmp_path):
    with pytest.raises(ValueError, match='member'):
        mapping(tmp_path, name='../lei-isin-20261028T000000.csv')
    with pytest.raises(ValueError, match='checksum'):
        mapping(tmp_path, lines=f'{BASE}00,{ISIN}\n')
    other_base = '000000000000000002'
    other = other_base + str(98-int(other_base+'00')%97).zfill(2)
    subset = mapping(tmp_path, lines=f'{LEI},{ISIN}\n{other},{ISIN}\n')
    master, audit = current_registry(subset, {ISIN:[dict(row_id='r',source_figi=FIGI)]}, capture(tmp_path), evaluated_on=DAY)
    assert not master['assertions'] and audit['rows'][0]['status']=='conflicting_issuer_mapping'


def test_query_constructions_are_candidates_not_assertions():
    audit = [dict(status='exact_figi_link', row_id='r', source_figi=FIGI, matches=[dict(reference_id='ref')])]
    queries = candidates(audit, {'ref':dict(metadata=dict(cusip='000000001',sedol='0000001'))})
    assert len(queries) == 7
    assert all(len(isin)==12 and isin_candidate(isin[:-1])==isin for isin in queries)
    assert candidates([dict(audit[0],status='no_identifier_link')], {}) == {}
