from copy import deepcopy
import pytest

from tools.facts.ishares_history import reported_months


def fixture():
    return '''<?xml version="1.0"?>
<ss:Workbook xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet">
<ss:Worksheet ss:Name="Disclaimers"><ss:Table><ss:Row>
<ss:Cell ss:HRef="https://example.test/?a=1&b=2"><ss:Data ss:Type="String">Source</ss:Data></ss:Cell>
</ss:Row></ss:Table></ss:Worksheet>
<ss:Worksheet ss:Name="Performance"><ss:Table>
<ss:Row><ss:Cell><ss:Data ss:Type="String">Expected fund</ss:Data></ss:Cell></ss:Row>
<ss:Row/>
<ss:Row><ss:Cell><ss:Data ss:Type="String">Fund Inception</ss:Data></ss:Cell><ss:Cell><ss:Data ss:Type="String">11/04/2008</ss:Data></ss:Cell></ss:Row>
<ss:Row/>
<ss:Row><ss:Cell><ss:Data ss:Type="String">Month End Date</ss:Data></ss:Cell><ss:Cell><ss:Data ss:Type="String">Monthly Total (NAV) Return</ss:Data></ss:Cell></ss:Row>
<ss:Row><ss:Cell><ss:Data ss:Type="String">Nov 30, 2008</ss:Data></ss:Cell><ss:Cell><ss:Data ss:Type="String">--</ss:Data></ss:Cell></ss:Row>
<ss:Row><ss:Cell><ss:Data ss:Type="String">Dec 31, 2008</ss:Data></ss:Cell><ss:Cell><ss:Data ss:Type="Number">4.76</ss:Data></ss:Cell></ss:Row>
<ss:Row><ss:Cell><ss:Data ss:Type="String">Jan 31, 2009</ss:Data></ss:Cell><ss:Cell><ss:Data ss:Type="Number">-8.47</ss:Data></ss:Cell></ss:Row>
</ss:Table></ss:Worksheet></ss:Workbook>'''.encode()


def run(content, **kwargs):
    return reported_months(content, fund_name='Expected fund', start='2008-12', end=kwargs.get('end', '2009-01'))


def test_published_nav_percentages_preserve_losses_source_and_unknown_inception_month():
    source = fixture(); before = deepcopy(source)
    result = run(source)
    assert result['months'] == [dict(month='2008-12', nominal_total_return=4.76/100),
                                dict(month='2009-01', nominal_total_return=-8.47/100)]
    assert source == before
    assert result['audit']['source_worksheet'] == 'Performance'
    assert result['audit']['full_workbook_xml_validated'] is False
    assert result['audit']['missing_published_dates'] == ['2008-11-30']
    assert result['audit']['calibration_validated'] is False
    with pytest.raises(ValueError, match='Missing issuer monthly'):
        reported_months(source, fund_name='Expected fund', start='2008-11', end='2009-01')


@pytest.mark.parametrize('old,new', [
    ('Expected fund', 'Wrong fund'), ('Monthly Total (NAV) Return', 'Monthly Price Return'),
    ('Dec 31, 2008', 'Dec 30, 2008'), ('Jan 31, 2009', 'Dec 31, 2008'),
    ('4.76', 'NaN'), ('4.76', '-100'),
    ('<ss:Data ss:Type="Number">4.76', '<ss:Data ss:Type="String">4.76'),
    ('<ss:Cell><ss:Data ss:Type="Number">4.76', '<ss:Cell ss:Formula="=1"><ss:Data ss:Type="Number">4.76'),
    ('<ss:Cell><ss:Data ss:Type="Number">4.76', '<ss:Cell ss:Index="3"><ss:Data ss:Type="Number">4.76'),
    ('Expected fund', 'Expected & fund'),
])
def test_invalid_identity_units_dates_values_and_cells_are_not_repaired(old, new):
    with pytest.raises(ValueError):
        run(fixture().replace(old.encode(), new.encode()))


def test_missing_month_and_duplicate_performance_sheet_fail():
    with pytest.raises(ValueError, match='Missing issuer monthly'):
        run(fixture(), end='2009-02')
    original = fixture()
    sheet = original[original.index(b'<ss:Worksheet ss:Name="Performance"'):original.index(b'</ss:Workbook>')]
    with pytest.raises(ValueError, match='layout'):
        run(original.replace(b'</ss:Workbook>', sheet+b'</ss:Workbook>'))
