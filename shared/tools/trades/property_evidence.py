"""Validate native property dependency groups, without assessing tax treatment.

The native ledger owns property identity and finalization. This reader checks
that its exported groups account for the closing queue and preserve the source
sale. It cannot turn a raw loss or a sale count into household materiality.
"""
from datetime import date

from tools.comparison.execution_tax import canadian_blocker_source


def groups(row):
    """Return validated groups, or None for an older export without this field.

    Unbound opening receipts prevent native per-property assessment. In that
    case an empty list means unavailable coverage, not an empty closing queue.
    """
    if 'canadian_property_blockers' not in row:
        return None
    try:
        items = row['canadian_property_blockers']
        status = row['canadian_finalization']
        closed, unbound = (status[k] for k in ('closed_unresolved_sales', 'unbound_opening_sales'))
        if (not isinstance(items, list)
                or any(type(n) is not int or n < 0 for n in (closed, unbound))):
            raise ValueError('invalid queue counts')
        if unbound:
            if items:
                raise ValueError('unbound opening receipts cannot have property coverage')
            return items
        properties, transactions, total = set(), set(), 0
        for item in items:
            if (not isinstance(item, dict) or set(item) != {'pending_sales', 'first'}
                    or type(item['pending_sales']) is not int or item['pending_sales'] <= 0):
                raise ValueError('invalid dependency count')
            first = item['first']
            fields = {'transaction', 'at', 'reason', 'source', 'property'}
            if (not isinstance(first, dict) or set(first) not in (fields, fields | {'missing_history'},
                    fields | {'missing_history', 'missing_purchase_bounds'}, fields | {'basis_window'})
                    or type(first['transaction']) is not int or not 0 <= first['transaction'] < 2**64
                    or not isinstance(first['at'], str)
                    or date.fromisoformat(first['at']).isoformat() != first['at']
                    or not isinstance(first['reason'], str) or not first['reason'].strip()
                    or first['source'] is None):
                raise ValueError('invalid property head')
            canadian_blocker_source(first)
            if first['property'] in properties or first['transaction'] in transactions:
                raise ValueError('duplicate property or source sale')
            properties.add(first['property'])
            transactions.add(first['transaction'])
            total += item['pending_sales']
        if total != closed:
            raise ValueError('dependency groups do not account for the closing queue')
        headline = row.get('canadian_finalization_blocker')
        if items:
            if min(items, key=lambda item: item['first']['transaction'])['first'] != headline:
                raise ValueError('property heads differ from the first unresolved sale')
        elif headline is not None:
            raise ValueError('empty queue has a blocker')
        return items
    except (KeyError, TypeError, ValueError, AttributeError) as error:
        raise ValueError('Native execution tax evidence has invalid property groups') from error
