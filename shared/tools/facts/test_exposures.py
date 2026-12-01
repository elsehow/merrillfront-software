"""Synthetic counterexamples: overlap, conservation, ambiguous IDs and stale feeds."""
import copy
from datetime import date, timedelta
import json
from pathlib import Path
import tempfile
import unittest
import xml.etree.ElementTree as ET

from exposures import aggregate, freshness, Identities, load_funds, parse, save_snapshot
from flex import security_positions, write_bundle
from test_flex import fixture

TODAY = date(2026, 10, 5)
POLICY = dict(equity_proxy={'Roth': 'VT'}, max_checked_age_days=7,
              max_holdings_age_days={'vanguard': 60, 'ishares': 7, 'schwab': 7})
SOURCE = dict(provider='vanguard', page='https://advisors.vanguard.com/example')


def raw(weight=40, stamp='2026-08-31'):
    return json.dumps({'latestEffectiveDate': stamp, stamp: {'equity': [
        dict(holdingName='Example', ticker='EX', percentOfFunds=weight,
             cusip='123456101', sedol='1234567', country='US')
    ]}}).encode()


def account(name, equity, bond=0, cash=0, reported=False):
    return dict(name=name, equity_usd=equity, bond_usd=bond, cash_usd=cash,
                balance_usd=equity+bond+cash, lot_backed=reported,
                security_classes={'EX':'Equity','EX.B':'Equity','FUND':'Equity','BOND':'Bond'})


def position(symbol, value, cusip='', fund=False):
    return dict(symbol=symbol, value_usd=value, cusip=cusip, description='Example',
                issuerCountryCode='US', subCategory='ETF' if fund else 'COMMON', listingExchange='NYSE')


class ExposuresTest(unittest.TestCase):
    def test_household_overlap_share_classes_and_assumption_conserve_dollars(self):
        funds = {s:parse('vanguard',raw()) for s in ['VT','FUND']}
        accounts=[account('Broker',200,100,50,True),account('Roth',100,50,20)]
        positions={'Broker':[position('EX',50,'123456101'),position('EX.B',50,'123456202'),
                             position('FUND',100,fund=True),position('BOND',100,fund=True)]}
        result=aggregate(accounts,positions,funds,POLICY)
        self.assertEqual(len(result['companies']),1)
        company=result['companies'][0]
        self.assertEqual([company[k] for k in ['direct_usd','funds_usd','assumed_vt_usd','total_usd']], [100,40,40,180])
        self.assertEqual(result['unresolved_usd'],120)
        self.assertEqual(result['equity_usd'],300)
        self.assertEqual(result['balance_usd'],520)
        self.assertEqual(result['assumed_equity_usd'],100)

    def test_unknown_account_is_not_silently_assumed_vt(self):
        r=aggregate([account('New account',200)],{}, {'VT':parse('vanguard',raw())}, POLICY)
        self.assertEqual(r['unresolved_usd'],200)
        self.assertEqual(r['assumed_equity_usd'],0)

    def test_missing_fund_retains_entire_exposure_as_gap(self):
        r=aggregate([account('Roth',100)],{}, {}, POLICY)
        self.assertEqual(r['mapped_usd'],0)
        self.assertEqual(r['unresolved_usd'],100)

    def test_source_and_native_allocation_must_reconcile(self):
        with self.assertRaisesRegex(ValueError,'disagree'):
            aggregate([account('Broker',100,reported=True)],{'Broker':[position('EX',99,'123456101')]},{},POLICY)

    def test_blank_weights_are_not_renormalized(self):
        d=json.loads(raw());d['2026-08-31']['equity'].append(dict(d['2026-08-31']['equity'][0],percentOfFunds=''))
        f=parse('vanguard',json.dumps(d).encode())
        self.assertEqual(f['published_weight'],.4)
        self.assertEqual(len(f['rows']),1)

    def test_overallocated_negative_and_nan_files_are_rejected(self):
        for bad in [101,-5,'NaN']:
            with self.assertRaises(ValueError):parse('vanguard',raw(bad))

    def test_vanguard_additional_data_keeps_rounded_and_missing_weight_gaps(self):
        payload = dict(holdingDetails=dict(asOfDate='10/01/2026', equityHoldings=[
            dict(securityLongDescription='Invented A', ticker='A', cusip='123456101',
                 sedol='1234567', isin='US1234561010', marketValuePercentage='60.00%'),
            dict(securityLongDescription='Invented B', ticker='B', marketValuePercentage='30.00%'),
            dict(securityLongDescription='Invented tiny', marketValuePercentage='0.00%'),
            dict(securityLongDescription='Invented missing'),
        ], shortTermReservesHoldings=[dict(marketValuePercentage='5.00%')]))
        fund = parse('vanguard', json.dumps(payload).encode())
        self.assertEqual(fund['as_of'], '2026-10-01')
        self.assertAlmostEqual(fund['published_weight'], .9)
        self.assertEqual(len(fund['rows']), 2)
        self.assertEqual(fund['rows'][0]['cusip'], '123456101')
        self.assertEqual(fund['rows'][0]['country'], '')
        self.assertEqual(fund['rows'][1]['cusip'], '')
        for weight in ['-1%', 'NaN', '101%']:
            payload['holdingDetails']['equityHoldings'][0]['marketValuePercentage'] = weight
            with self.subTest(weight=weight), self.assertRaises(ValueError):
                parse('vanguard', json.dumps(payload).encode())

    def test_vanguard_portfolio_holding_page(self):
        def row(name, weight, **ids):
            return dict(dict(type='portfolioHolding', asOfDate='2026-10-31T00:00:00-04:00', longName=name,
                             ticker=name[-1], percentWeight=weight, marketValue=1.5), **ids)
        page = dict(size=3, asOfDate='2026-10-31T00:00:00-04:00', fund=dict(entity=[
            row('Invented A', '60.00', cusip='123456101', sedol='1234567', isin='US1234561010'),
            row('Invented B', '39.50', sedol='7654321'),
            row('Invented C', '0.00', cusip='223456101')]))
        fund = parse('vanguard', json.dumps(page).encode())
        self.assertEqual(fund['as_of'], '2026-10-31')
        self.assertAlmostEqual(fund['published_weight'], .995)
        self.assertEqual([r['cusip'] for r in fund['rows']], ['123456101', ''])
        self.assertEqual(fund['rows'][0]['isin'], 'US1234561010')
        self.assertEqual(fund['coverage']['zero_weight_equity_rows'], 1)
        for change in (dict(size=4), dict(asOfDate='2026-11-30T00:00:00-04:00')):
            with self.subTest(change=change), self.assertRaises(ValueError):
                parse('vanguard', json.dumps(dict(page, **change)).encode())

    def test_shared_sedol_links_a_cusipless_fund_holding(self):
        a=dict(name='A',ticker='A',country='US',cusip='123456101',sedol='1234567')
        b=dict(a,cusip='')
        ids=Identities([a,b])
        self.assertEqual(ids.resolve(a),ids.resolve(b))

    def test_ambiguous_ticker_does_not_merge_companies(self):
        a=dict(name='A',ticker='X',country='US',cusip='123456101')
        b=dict(a,name='B',cusip='654321101')
        ids=Identities([a,b])
        self.assertEqual(ids.resolve(dict(ticker='X',country='US')),(None,False))
        self.assertEqual(ids.resolve(dict(ticker='X',country='CA')),(None,False))

    def test_unique_ticker_country_match_is_labeled_estimated(self):
        a=dict(name='A',ticker='X',country='US',cusip='123456101')
        ids=Identities([a]);self.assertTrue(ids.resolve(dict(ticker='X',country='US'))[1])

    def test_freshness_uses_source_date_and_separate_check_date(self):
        r=dict(provider='vanguard',as_of='2026-08-31',checked_on='2026-10-05')
        self.assertEqual(freshness(r,POLICY,TODAY),[])
        self.assertEqual(len(freshness(r,POLICY,TODAY+timedelta(days=8))),1)
        r['as_of']='2026-07-31'
        self.assertIn('Holdings are',freshness(r,POLICY,TODAY)[0])
        r.update(provider='ishares',as_of='2026-09-25')
        self.assertIn('limit 7',freshness(r,POLICY,TODAY)[0])

    def test_future_receipt_rejected(self):
        with self.assertRaises(ValueError):
            freshness(dict(provider='vanguard',as_of='2026-10-06',checked_on='2026-10-05'),POLICY,TODAY)

    def test_cache_hash_failure_becomes_gap_not_trusted_data(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d); receipt=save_snapshot(path,'VT',SOURCE,raw(),SOURCE['page'],TODAY)
            (path/receipt['file']).write_bytes(b'changed')
            funds,sources=load_funds(path,{'VT':SOURCE},POLICY,TODAY)
            self.assertEqual(funds,{})
            self.assertIn('hash mismatch',sources[0]['warnings'][0])

    def test_failed_refresh_preserves_last_good_file_and_warns(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d);save_snapshot(path,'VT',SOURCE,raw(),SOURCE['page'],TODAY)
            before=(path/'VT.json').read_bytes()
            with self.assertRaises(ValueError):save_snapshot(path,'VT',SOURCE,raw(110),SOURCE['page'],TODAY)
            self.assertEqual(before,(path/'VT.json').read_bytes())
            (path/'VT.error.json').write_text(json.dumps(dict(attempted_on='2026-10-05',error='Provider unavailable')))
            funds,sources=load_funds(path,{'VT':SOURCE},POLICY,TODAY)
            self.assertIn('VT',funds)
            self.assertIn('Refresh failed',sources[0]['warnings'][0])

    def test_ishares_csv_preamble_and_non_equity_are_handled(self):
        b=b'Fund\nFund Holdings as of,"Oct 02, 2026"\n\nTicker,Name,Sector,Asset Class,Weight (%),Location\nEX,Example,Technology,Equity,40,United States\nUSD,Cash,Cash,Cash,60,United States\n'
        f=parse('ishares',b)
        self.assertEqual(f['as_of'],'2026-10-02');self.assertEqual(f['published_weight'],.4)
        self.assertEqual(f['rows'][0]['country'],'US')

    def test_ishares_current_date_format_and_trailing_blank_row_are_accepted(self):
        # The US site now writes "02-Oct-2026" and ends the file with a non-breaking space.
        b=('Fund\nFund Holdings as of,"02-Oct-2026"\n\nTicker,Name,Sector,Asset Class,Weight (%),Location\n'
           'EX,Example,Technology,Equity,40,United States\nUSD,Cash,Cash,Cash,60,United States\n\xa0\n').encode()
        f=parse('ishares',b)
        self.assertEqual(f['as_of'],'2026-10-02');self.assertEqual(f['published_weight'],.4)
        with self.assertRaises(ValueError):parse('ishares',b.replace(b'02-Oct-2026',b'2026/10/02'))
        with self.assertRaises(ValueError):parse('ishares',b.replace('\xa0'.encode(),b'stray'))

    def test_ishares_disclaimer_footer_after_blank_row_is_ignored(self):
        # Downloaded files end with a blank row and a one-cell legal disclaimer.
        b=('Fund\nFund Holdings as of,"Nov 13, 2026"\n\nTicker,Name,Sector,Asset Class,Weight (%),Location\n'
           'EX,Example,Technology,Equity,40,United States\nUSD,Cash,Cash,Cash,60,United States\n\n'
           '"The content contained herein is owned or licensed by an invented provider."\n').encode()
        f=parse('ishares',b)
        self.assertEqual(f['as_of'],'2026-11-13');self.assertEqual(len(f['rows']),1)
        with self.assertRaises(ValueError):
            parse('ishares',b+b'LATE,Late row,Technology,Equity,1,United States\n')

    def test_schwab_mixed_dates_rejected_and_cash_not_company(self):
        header='As-Of-Date,Symbol,Percent of Assets,Name,Country,Sector\n'
        body='2026-10-02,EX,40,Example,US,Technology\n2026-10-02,USD,60,Cash,US,Cash\n'
        self.assertEqual(parse('schwab',(header+body).encode())['published_weight'],.4)
        with self.assertRaises(ValueError):parse('schwab',(header+body.replace('USD,','USD,').replace('2026-10-02,USD','2026-10-01,USD')).encode())

    def test_metadata_extraction_uses_verified_source_and_aggregates_lots(self):
        root=fixture();row=root.find('./FlexStatements/FlexStatement/OpenPositions/OpenPosition')
        row.set('conid','test');row.set('cusip','123456101');row.set('description','Example ETF');row.set('subCategory','ETF');row.set('listingExchange','ARCA')
        root.find('./FlexStatements/FlexStatement/OpenPositions').append(copy.deepcopy(row))
        with tempfile.TemporaryDirectory() as d:
            source=Path(d)/'source.xml';ET.ElementTree(root).write(source)
            manifest=write_bundle(source,Path(d)/'bundle')
            audit,rows=security_positions(manifest)
            self.assertEqual(len(rows),1);self.assertEqual(rows[0]['value_usd'],1800)
            self.assertEqual(audit['open_lot_count'],2)
            (manifest.parent/'Household_Snapshot.xml').write_bytes(b'changed')
            with self.assertRaises(ValueError):security_positions(manifest)


if __name__=='__main__':unittest.main()
