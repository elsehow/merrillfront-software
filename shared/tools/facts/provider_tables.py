"""Read retained provider holdings bytes with the offline native importer."""
from decimal import Decimal

from tools.facts import native_readers


def _decimal_cells(records):
    for record in records:
        for name, value in record.items():
            if isinstance(value, dict):
                record[name] = Decimal(value['decimal'])


def _source(provider, raw):
    source = native_readers.read_reference(provider, raw)
    _decimal_cells(source['records'])
    return source


def vanguard_source(raw):
    try:
        source = native_readers.read_reference('vanguard', raw)
    except ValueError as error:
        raise ValueError(f'Malformed composition payload: {error}') from error
    _decimal_cells(source['equity'])
    for records in source['categories'].values():
        _decimal_cells(records)
    return source


def ishares_source(raw):
    source = _source('ishares', raw)
    return source['as_of'], source['records'], source['fund_name']


def schwab_records(raw):
    source = _source('schwab', raw)
    return source['as_of'], source['records']
