"""Search proposes exact lots; only the native boundary selects economically."""
import pytest
from .proposals import lot_neighbors


def request_fixture():
    return dict(lots=[dict(symbol='AAA',value_usd=100,basis_usd=50,basis_cad=140,acquired='2020-01-01'),
                      dict(symbol='AAA',value_usd=200,basis_usd=220,basis_cad=100,acquired='2026-01-01'),
                      dict(symbol='BBB',value_usd=100,basis_usd=80,basis_cad=80,acquired='2020-01-01')],
        candidates=[dict(id='baseline',sales=[dict(lot=0,fraction=.5)],buys=[],fees_usd=1)])


def test_neighbors_change_basis_without_changing_security_amounts():
    request=request_fixture()
    proposals=lot_neighbors(request,'baseline')
    assert proposals
    for candidate in proposals:
        assert candidate['buys']==[] and candidate['fees_usd']==1
        assert sum(request['lots'][s['lot']]['value_usd']*s['fraction'] for s in candidate['sales'])==pytest.approx(50)
        assert all(request['lots'][s['lot']]['symbol']=='AAA' for s in candidate['sales'])
        assert all(0<s['fraction']<=1 for s in candidate['sales'])
    assert proposals[0]['sales']==[dict(lot=1,fraction=.25)]
    assert lot_neighbors(request,'baseline',restricted=[1])==[]
    assert request==request_fixture()


def test_refinement_is_bounded_deduplicated_and_centered_on_native_choice():
    request=request_fixture()
    request['candidates']+=lot_neighbors(request,'baseline')
    assert lot_neighbors(request,request['candidates'][1]['id'],refine=True)==[]


def test_neighbor_requires_a_new_fee_booking_for_replaced_lots():
    request = request_fixture()
    request['candidates'][0]['fee_breakdown'] = dict(
        sale_commissions_usd=[.75], buy_commissions_usd=[], spread_allowance_usd=.25,
    )
    proposals = lot_neighbors(request, 'baseline')
    assert proposals and all('fee_breakdown' not in candidate for candidate in proposals)
    assert request['candidates'][0]['fee_breakdown']['sale_commissions_usd'] == [.75]

