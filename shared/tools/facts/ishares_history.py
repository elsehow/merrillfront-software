"""Read the issuer's monthly NAV return worksheet from original workbook bytes."""

from tools.facts import native_readers


def reported_months(content, *, fund_name, start, end):
    if not isinstance(fund_name, str) or not fund_name:
        raise ValueError('Require original workbook bytes and an expected fund name')
    return native_readers.read_reference('ishares-history', content, fund_name, start, end)
