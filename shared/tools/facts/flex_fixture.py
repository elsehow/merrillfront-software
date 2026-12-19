"""Synthetic Flex XML shared by importer/native integration tests."""
import xml.etree.ElementTree as ET


def fixture():
    root = ET.Element('FlexQueryResponse', type='AF')
    s = ET.SubElement(ET.SubElement(root, 'FlexStatements'), 'FlexStatement',
                      accountId='fixture', fromDate='20260101', toDate='20261002')
    ET.SubElement(s, 'AccountInformation', accountId='fixture', currency='USD')
    def row(section, tag, **fields):
        parent = s.find(section)
        if parent is None:
            parent = ET.SubElement(s, section)
        return ET.SubElement(parent, tag, accountId='fixture', **fields)
    for c, ending, dividend, interest in [('BASE_SUMMARY', '107', '5', '2.4'), ('USD', '100', '5', '1'), ('CAD', '10', '0', '2')]:
        row('CashReport','CashReportCurrency', currency=c, fromDate='20260101', toDate='20261002',
            startingCash=ending, endingCash=ending, endingSettledCash=ending, dividends=dividend,
            brokerInterest=interest, paymentInLieu='0', withholdingTax='0', depositWithdrawals='0')
    row('OpenPositions','OpenPosition', currency='USD', assetCategory='STK', levelOfDetail='LOT',
        symbol='VTI', position='10', markPrice='90', positionValue='900', costBasisMoney='1000',
        fifoPnlUnrealized='-100', openDateTime='20240101', holdingPeriodDateTime='20240101', reportDate='20261002')
    common = dict(symbol='VTI', assetCategory='STK', currency='USD')
    row('Trades','Order', **common, fifoPnlRealized='-20')
    row('Trades','Trade', **common, tradeID='one', tradeDate='20260201', openCloseIndicator='C',
        quantity='-2', tradePrice='90', proceeds='180', ibCommission='0', ibCommissionCurrency='USD', cost='-200', fifoPnlRealized='-20')
    row('Trades','Lot', **common, quantity='2', openDateTime='20250110', holdingPeriodDateTime='20250110', notes='LT', cost='220', fifoPnlRealized='-40')
    row('Trades','WashSale', **common, quantity='1', openDateTime='20260110', holdingPeriodDateTime='20250110', notes='LT', fifoPnlRealized='20')
    row('CorporateActions','CorporateAction', symbol='MERGED', currency='USD', reportDate='20260201', fifoPnlRealized='5')
    ET.SubElement(s,'Transfers')
    for symbol, st, lt in [('VTI','0','-20'), ('MERGED','5','0')]:
        row('FIFOPerformanceSummaryInBase','FIFOPerformanceSummaryUnderlying', symbol=symbol,
            assetCategory='STK', realizedSTProfit=st, realizedSTLoss='0', realizedLTProfit='0',
            realizedLTLoss=lt, totalRealizedPnl=str(int(st)+int(lt)))
    for ident, c, kind, amount in [('d','USD','Dividends','5'),('i','USD','Broker Interest Received','1'),('c','CAD','Broker Interest Received','2')]:
        row('CashTransactions','CashTransaction', symbol='VTI', currency=c, type=kind, amount=amount,
            dateTime='20260201', transactionID=ident, description='synthetic payment', dividendType='Ordinary Dividend')
    ET.SubElement(ET.SubElement(s,'ConversionRates'),'ConversionRate', fromCurrency='CAD', toCurrency='USD', rate='.7', reportDate='20261002')
    return root



def normalize(source):
    """What the importer derives from one Flex XML: positions, realized rows, audit."""
    from native_readers import read
    report = read('flex', 'derive', source)
    return report['positions'].encode(), report['realized'].encode(), report['audit']
