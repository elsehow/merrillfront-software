from copy import deepcopy
import pytest
from tools.comparison.contract import seal
from tools.facts.issuer_review import retain, decision, apply, validate_decision


def fixture(tmp_path):
    document = retain(b'Invented corporate notice', 'Old shares ceased on 2026-10-01.', root=tmp_path,
        source_uri='https://example.invalid/notice', observed_on='2026-10-28', extraction='Invented test text')
    row = dict(name='Invented Shares', ticker='INV', figi='BBG000000001', weight='0.2')
    review = decision('provider', row, disposition='source_conflict', rationale='Retired instrument is still supplied',
        next_action='Obtain corrected dated identifier evidence', valid_from='2026-10-01', valid_to='2026-11-01',
        reviewed_on='2026-10-28', citations=[dict(document=document,quote='Old shares ceased on 2026-10-01.')], evidence_root=tmp_path)
    return row, review


def test_weight_change_reuses_review_but_identifier_change_and_expiry_do_not(tmp_path):
    row, review = fixture(tmp_path)
    def run(r=row, day='2026-10-28'):
        return apply('provider',r,[review],as_of=day,evaluated_on=day,evidence_root=tmp_path)
    assert run(dict(row,weight='0.9')) == review
    assert run(dict(row,figi='BBG000000002')) is None
    assert run(day='2026-11-01') is None


def test_quotes_tampering_and_overlapping_reviews_cannot_auto_resolve(tmp_path):
    row, review = fixture(tmp_path)
    changed = deepcopy(review);changed['citations'][0]['quote']='Unsupported assertion'
    with pytest.raises(ValueError,match='Quote'):
        validate_decision(seal(changed),tmp_path)
    other = seal(dict(review,rationale='Conflicting disposition',disposition='needs_evidence'))
    with pytest.raises(ValueError,match='Conflicting'):
        apply('provider',row,[review,other],as_of='2026-10-28',evaluated_on='2026-10-28',evidence_root=tmp_path)
    raw = tmp_path / (review['citations'][0]['document']['source_sha256']+'.raw')
    raw.write_bytes(b'changed')
    with pytest.raises(ValueError,match='bytes'):
        validate_decision(review,tmp_path)
