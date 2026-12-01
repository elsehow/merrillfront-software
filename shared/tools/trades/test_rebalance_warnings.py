"""Source metadata is transported, never replaced by a fresh-download date."""
from datetime import date
from tools.trades.test_composition import bundle
from tools.trades.rebalance_warnings import context


def test_context_keeps_holdings_and_check_dates_separate(tmp_path):
    frozen=bundle(tmp_path)
    facts=context(frozen,evaluated_on=date(2026,11,10),identity_basis='identifiers_only_v1')
    source=facts['sources'][0]
    assert source['as_of']=='2026-10-01'
    assert source['checked_on']=='2026-10-05'
    assert source['max_holdings_age_days']==40
    assert source['source_id']==frozen['snapshots']['VT']['content_sha256']
    assert facts['evaluated_on']=='2026-11-10'
    assert context({},evaluated_on=date(2026,11,10), identity_basis=None)['sources']==[]
