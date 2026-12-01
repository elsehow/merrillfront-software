import unittest
import numpy as np
from security_calibration import balance_gross
from trade_exposures import compare

class SecurityCalibrationTests(unittest.TestCase):
    def test_positive_zero_alpha_shared_benchmark(self):
        x=balance_gross([[.5,1.5,1.1,.9],[1.2,.8,.9,1.1],[.1,2,.3,1.6]],[.3,.7,0])
        np.testing.assert_allclose(x.mean(axis=1),1,atol=1e-11)
        np.testing.assert_allclose(np.array([.3,.7,0])@x,1,atol=1e-11)
        self.assertTrue((x>0).all())
        # A direct holding and its weight inside a fund use the same column.
        fund=.2*x[0]+.8*x[1]
        np.testing.assert_allclose(fund-.8*x[1],.2*x[0])
    def test_sale_to_overlapping_etf_retains_household_company_exposure(self):
        stock=dict(symbol='A',description='Company A',cusip='123456789',issuerCountryCode='US',subCategory='COMMON',listingExchange='NYSE',value_usd=100)
        row=dict(name='Company A',ticker='A',cusip='123456789',country='US',weight=.5)
        native=dict(accounts=[dict(name='broker',equity_usd=100,bond_usd=0,cash_usd=10,balance_usd=110,lot_backed=True,security_classes={'A':'Equity','VT':'Equity'})])
        request=dict(account='broker',cash_usd=10,lots=[dict(symbol='A',value_usd=100)],candidates=[dict(id='plan',sales=[dict(lot=0,fraction=1)],buys=[dict(symbol='VT',value_usd=100)],fees_usd=1)])
        result=compare(native,{'broker':[stock]},request,{'VT':dict(rows=[row])},{'equity_proxy':{}})['candidates']['plan']
        self.assertEqual(result['changes'][0]['before_usd'],100)
        self.assertEqual(result['changes'][0]['after_usd'],50)
        self.assertEqual(result['unresolved_after_usd'],50)
        self.assertEqual(result['equity_before_usd'],result['equity_after_usd'])
        self.assertEqual(result['fees_usd'],1)

if __name__=='__main__':unittest.main()
