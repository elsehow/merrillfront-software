"""Invented public metadata and securities; no observed holdings."""
from copy import deepcopy
from datetime import timedelta
import json

import pytest

from tools.comparison.contract import seal
from tools.facts.compositions import Store
from tools.facts.security_identities import candidates, review, reviewed_rows
from tools.facts.test_compositions import catalog, raw, TODAY


def fixture(tmp_path):
    store = Store(tmp_path, catalog())
    stamp = '2026-10-01'
    raw = json.dumps({'latestEffectiveDate': stamp, stamp: {'equity': [
        dict(holdingName='Invented US', ticker='SAME', country='US', cusip='123456101', percentOfFunds=50),
        dict(holdingName='Invented Canada', ticker='SAME', country='CA', cusip='654321101', percentOfFunds=40),
        dict(holdingName='Unknown identity', ticker='MISSING_ID', country='US', percentOfFunds=10),
    ]}}).encode()
    store.ingest('VT', raw, TODAY)
    bundle = store.freeze(['VT'], TODAY)
    securities = [dict(ticker='SAME', name='Invented US'), dict(ticker='UNKNOWN', name='Unknown')]
    return bundle, securities


def test_ticker_collisions_generate_candidates_not_decisions(tmp_path):
    bundle, securities = fixture(tmp_path)
    result = candidates(bundle, securities)
    assert len(result['SAME']) == 2
    assert result['UNKNOWN'] == []
    assert {c['metadata']['country'] for c in result['SAME']} == {'US', 'CA'}
    assert all(c['evidence'][0]['snapshot_id'] == bundle['snapshots']['VT']['content_sha256']
               for c in result['SAME'])
    assert candidates(bundle, [dict(ticker='MISSING_ID')])['MISSING_ID'] == []


def test_review_requires_explicit_complete_content_addressed_choices(tmp_path):
    bundle, securities = fixture(tmp_path)
    options = candidates(bundle, securities)
    chosen = next(c for c in options['SAME'] if c['metadata']['country'] == 'US')
    choices = {'SAME': chosen['content_sha256'], 'UNKNOWN': None}
    receipt = review(bundle, securities, choices, 'Reviewed invented issuer and country')
    assert reviewed_rows(bundle, securities, receipt) == [chosen['metadata']]
    assert receipt['decisions']['UNKNOWN'] is None
    with pytest.raises(ValueError, match='every security'):
        review(bundle, securities, {'SAME': chosen['content_sha256']}, 'Incomplete')
    with pytest.raises(ValueError, match='rationale'):
        review(bundle, securities, choices, '')
    with pytest.raises(ValueError, match='absent or changed'):
        review(bundle, securities, dict(choices, SAME=0), 'Not a content identity')
    with pytest.raises(ValueError, match='absent or changed'):
        review(bundle, securities, dict(choices, UNKNOWN=chosen['content_sha256']), 'Wrong symbol')


def test_modified_metadata_or_input_requires_rereview(tmp_path):
    bundle, securities = fixture(tmp_path)
    choices = {s: None for s in candidates(bundle, securities)}
    receipt = review(bundle, securities, choices, 'Leave unresolved')
    changed = deepcopy(receipt)
    changed['reason'] = 'Changed without resealing'
    with pytest.raises(ValueError, match='Changed identity review'):
        reviewed_rows(bundle, securities, changed)
    changed = seal(dict(receipt, direct_rows=[dict(ticker='SAME', cusip='999999101')]))
    with pytest.raises(ValueError, match='dependencies changed'):
        reviewed_rows(bundle, securities, changed)
    changed_securities = [dict(securities[0], name='Different issuer'), securities[1]]
    with pytest.raises(ValueError, match='dependencies changed'):
        reviewed_rows(bundle, changed_securities, receipt)
    changed_bundle = deepcopy(bundle)
    snapshot = changed_bundle['snapshots']['VT']
    snapshot['fund']['rows'][0]['name'] = 'Changed source issuer'
    changed_bundle['snapshots']['VT'] = seal(snapshot)
    from tools.comparison.contract import digest
    changed_bundle['composition_id'] = digest({s: v['content_sha256'] for s, v in changed_bundle['snapshots'].items()})
    changed_bundle = seal(changed_bundle)
    with pytest.raises(ValueError, match='dependencies changed'):
        reviewed_rows(changed_bundle, securities, receipt)


@pytest.mark.parametrize('malformed', [None, [], seal({}), seal({'decisions': []})])
def test_malformed_reviews_fail_as_validation_errors(tmp_path, malformed):
    bundle, securities = fixture(tmp_path)
    with pytest.raises(ValueError):
        reviewed_rows(bundle, securities, malformed)


def test_duplicate_or_blank_input_symbols_rejected(tmp_path):
    bundle, securities = fixture(tmp_path)
    for bad in [[securities[0], securities[0]], [dict(ticker=' ')]]:
        with pytest.raises(ValueError, match='distinct nonempty'):
            candidates(bundle, bad)


def test_share_classes_and_linked_foreign_listing_do_not_infer_adr_parent(tmp_path):
    store = Store(tmp_path, catalog())
    stamp = '2026-10-01'
    rows = [
        dict(ticker='CLASS_A', cusip='123456101', sedol='1111111', country='GB'),
        dict(ticker='CLASS_B', cusip='123456202', sedol='2222222', country='GB'),
        dict(ticker='LOCAL', sedol='1111111', country='GB'),
        # A shared issuer description is not evidence linking an ADR's issuer.
        dict(ticker='ADR', cusip='654321101', country='US'),
    ]
    for row in rows:
        row.update(holdingName='Invented issuer', percentOfFunds=25)
    store.ingest('VT', json.dumps({
        'latestEffectiveDate': stamp, stamp: {'equity': rows},
    }).encode(), TODAY)
    securities = [dict(ticker=row['ticker'], name='Invented issuer') for row in rows]
    options = candidates(store.freeze(['VT'], TODAY), securities)
    assert all(len(values) == 1 for values in options.values())
    assert {options[s][0]['company'] for s in ('CLASS_A', 'CLASS_B', 'LOCAL')} == {'cusip-issuer:123456'}
    assert options['ADR'][0]['company'] == 'cusip-issuer:654321'


def test_ticker_reuse_in_a_new_snapshot_requires_a_new_identity_review(tmp_path):
    store = Store(tmp_path, catalog())
    store.ingest('VT', raw(), TODAY)
    before = store.freeze(['VT'], TODAY)
    securities = [dict(ticker='A', name='Invented direct security')]
    choice = candidates(before, securities)['A'][0]['content_sha256']
    receipt = review(before, securities, {'A': choice}, 'Reviewed invented original issuer')

    # An invented corporate action changes the issuer behind the same ticker.
    later = TODAY + timedelta(days=1)
    data = json.loads(raw(stamp='2026-10-06'))
    data['2026-10-06']['equity'][0].update(cusip='345678101', holdingName='Invented successor')
    attempt = store.ingest('VT', json.dumps(data).encode(), later)
    assert attempt['status'] == 'needs_review'
    store.accept('VT', attempt['snapshot'], later, 'Reviewed invented source change')
    after = store.freeze(['VT'], later)
    with pytest.raises(ValueError, match='absent or changed'):
        reviewed_rows(after, securities, receipt)
    assert reviewed_rows(before, securities, receipt)[0]['cusip'] == '123456101'
    replacement = candidates(after, securities)['A'][0]['content_sha256']
    assert replacement != choice
    new_receipt = review(after, securities, {'A': replacement}, 'Reviewed invented successor issuer')
    assert reviewed_rows(after, securities, new_receipt)[0]['cusip'] == '345678101'
