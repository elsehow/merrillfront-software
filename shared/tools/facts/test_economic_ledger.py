"""Invented evidence corruption, staleness, authority and identity checks."""
from copy import deepcopy
from datetime import date
import pytest
from tools.comparison.contract import seal
from tools.demo.economic_identity import reference
from tools.demo.security_identity import reference as issuer_reference
from tools.facts.economic_ledger import admit
from tools.facts.security_master import create,revise


def setup(tmp_path):
    review,authorities=reference(tmp_path)
    a,records,_=issuer_reference();master=revise(create(a),**records)
    return review,dict(authorities=authorities,evidence_root=tmp_path,master=master,today=date(2026,10,28),max_age_days=7)


def test_reviewed_signed_ledger_preserves_values_and_dated_identity(tmp_path):
    review,args=setup(tmp_path);ledgers,audit=admit(review,**args)
    assert ledgers['SIGNED']==review['funds']['SIGNED']['ledger']
    assert len(audit['resolutions']['SIGNED'])==2 and audit['arithmetic_validated'] is False
    assert admit(review,**args)==(ledgers,audit)


@pytest.mark.parametrize('case',['changed_bytes','expired','authority','issuer','extra_identity','source','source_rows','unsealed','null_delta','date'])
def test_unreviewed_stale_or_conflicting_input_is_rejected(tmp_path,case):
    review,args=setup(tmp_path);fund=review['funds']['SIGNED']
    if case=='changed_bytes':next(tmp_path.glob('*.raw')).write_bytes(b'changed')
    elif case=='expired':args['today']=date(2026,11,5)
    elif case=='authority':args['authorities']['invented_economic_reviewer']['claims']=['nav']
    elif case=='issuer':fund['identities']['1'*64]['company:cedar']['metadata']['cusip']='999999999'
    elif case=='extra_identity':fund['identities']['2'*64]={'company:cedar':fund['identities']['1'*64]['company:cedar']}
    elif case=='source':fund['ledger']['source_id']='0'*64
    elif case=='source_rows':fund['ledger']['source_rows']=4
    elif case=='null_delta':fund['ledger']['rows'][2]['exposure']['company_exposure']=None
    elif case=='date':fund['as_of']='2026-10-27'
    elif case=='unsealed':review['schema_version']=2
    if case!='unsealed':review=seal(review)
    with pytest.raises(ValueError):admit(review,**args)


def test_admission_is_invalidated_by_changed_validator(tmp_path):
    from tools.facts.economic_ledger import verify_retained
    review,args=setup(tmp_path);_,admission=admit(review,**args)
    verify_retained(admission)
    admission=seal(dict(admission,implementation_id='0'*64))
    with pytest.raises(ValueError,match='software changed'):verify_retained(admission)
