"""Invented identifiers; no country, listing or parent inference."""
from tools.facts.exposures import Identities


def row(ticker='SAME', cusip='', sedol='', country='US', name='Invented'):
    return dict(ticker=ticker, cusip=cusip, sedol=sedol, country=country, name=name)


def test_nullable_ids_and_large_conflicting_links_stay_unresolved():
    empty = row(cusip=None, sedol=None)
    assert Identities([empty]).resolve(empty) == (None, False)
    records = [row(cusip=f'{i:06d}101', sedol='9999999') for i in range(2000, 0, -1)]
    identities = Identities(records)
    assert all(identities.resolve(r) == (None, False) for r in records)


def test_share_classes_combine_but_unlinked_adr_does_not():
    a = row(cusip='123456101')
    b = row(ticker='SAME.B', cusip='123456202')
    adr = row(ticker='ADR', cusip='654321101', name='Invented ADR of same named issuer')
    identities = Identities([a, b, adr])
    assert identities.resolve(a) == identities.resolve(b) == ('cusip-issuer:123456', False)
    assert identities.resolve(adr) == ('cusip-issuer:654321', False)


def test_ticker_country_collision_is_unresolved_and_unique_match_estimated():
    a, b = row(cusip='123456101'), row(cusip='654321101')
    assert Identities([a, b]).resolve(row()) == (None, False)
    assert Identities([a]).resolve(row()) == ('cusip-issuer:123456', True)
    assert Identities([a]).resolve(row(country='CA')) == (None, False)
    assert Identities([a]).resolve(row(cusip='999999101')) == (None, False)


def test_conflicting_sedol_does_not_merge_two_cusip_issuers():
    a = row(cusip='123456101', sedol='1234567')
    b = row(cusip='654321101', sedol='1234567')
    for records in ([a, b], [b, a]):
        identities = Identities(records)
        assert identities.resolve(a) == identities.resolve(b) == (None, False)
        assert identities.resolve(row()) == (None, False)
        assert identities.conflicted


def test_consistent_links_are_order_independent_but_not_country_inference():
    a = row(cusip='123456101', sedol='1234567', country='')
    b = row(ticker='FOREIGN', sedol='1234567', country='CA')
    for records in ([a, b], [b, a]):
        identities = Identities(records)
        assert identities.resolve(a) == identities.resolve(b) == ('cusip-issuer:123456', False)
        assert identities.resolve(row(country='US')) == (None, False)
        assert identities.resolve(row(ticker='FOREIGN', country='CA')) == ('cusip-issuer:123456', True)
