"""Read native basis-attribution observations; no tax assessment or allocation."""
from datetime import date
from decimal import Decimal, InvalidOperation
from uuid import UUID


REASONS = {'unsupported_basis_recipient_or_ownership_change',
           'intervening_pool_reduction_basis_timing', 'missing_basis_destination',
           'non_taxable_replacement_treatment_unresolved'}


def validate(diagnostic):
    if 'basis_window' not in diagnostic:
        return
    try:
        def fields(value, expected):
            if not isinstance(value, dict) or set(value) != set(expected.split()):
                raise ValueError('invalid observation fields')
        def day(raw):
            value = date.fromisoformat(raw)
            if value.isoformat() != raw:
                raise ValueError('noncanonical date')
            return value
        def identity(raw):
            if not isinstance(raw, str) or str(UUID(raw)) != raw:
                raise ValueError('invalid identity')
        def transaction(raw):
            if type(raw) is not int or not 0 <= raw < 2**64:
                raise ValueError('invalid transaction')
        def quantity(raw):
            if not isinstance(raw, str) or not Decimal(raw).is_finite() or Decimal(raw) <= 0:
                raise ValueError('invalid native quantity')
        def held(raw, acquired):
            # Shares of an acquisition its own lots still hold at the close.
            if not isinstance(raw, str) or not Decimal(raw).is_finite() or not 0 <= Decimal(raw) <= Decimal(acquired):
                raise ValueError('invalid held quantity')
        window = diagnostic['basis_window']
        fields(window, 'modeled prefixes reported')
        if diagnostic['reason'] not in REASONS or not isinstance(diagnostic.get('source'), dict):
            raise ValueError('invalid attribution context')
        model = window['modeled']
        fields(model, 'source_transaction property disposed_property_shares accounts requested_from through '
               'checkpoint_date observed_from acquisitions closing_positions closing_point '
               'pool_reductions_after_sale ownership_changes'
               + (' non_taxable_accounts' if 'non_taxable_accounts' in model else '')
               + (' ownership_transfers' if 'ownership_transfers' in model else ''))
        transaction(model['source_transaction'])
        if (model['source_transaction'] != diagnostic['transaction']
                or model['property'] != diagnostic['property']):
            raise ValueError('different source window')
        quantity(model['disposed_property_shares'])
        start, end, checkpoint, observed = (day(model[k]) for k in
            ('requested_from', 'through', 'checkpoint_date', 'observed_from'))
        if not start <= day(diagnostic['at']) <= end or observed != max(start, checkpoint) or observed > end:
            raise ValueError('different observation interval')
        accounts = model['accounts']
        if (not isinstance(accounts, list) or not accounts or len(set(accounts)) != len(accounts)
                or diagnostic['source']['account'] not in accounts):
            raise ValueError('missing source account')
        for account in accounts:
            identity(account)
        non_taxable = model.get('non_taxable_accounts', [])
        if (not isinstance(non_taxable, list) or len(non_taxable) != len(set(non_taxable))
                or any(account not in accounts for account in non_taxable)
                or diagnostic['source']['account'] in non_taxable):
            raise ValueError('invalid non-taxable custody scope')
        closing = model['closing_point']
        fields(closing, 'After')  # A bound source sale is itself a recorded operation.
        transaction(closing['After'])
        if closing['After'] < model['source_transaction']:
            raise ValueError('closing point precedes source')
        for name in ('pool_reductions_after_sale', 'ownership_changes'):
            values = model[name]
            if not isinstance(values, list) or values != sorted(set(values)):
                raise ValueError('invalid operation sequence')
            for value in values:
                transaction(value)
                if value > closing['After'] or (name == 'pool_reductions_after_sale' and value <= model['source_transaction']):
                    raise ValueError('operation outside window')
        if 'ownership_transfers' in model:
            transfers = model['ownership_transfers']
            if not isinstance(transfers, list):
                raise ValueError('invalid ownership records')
            recorded = []
            for transfer in transfers:
                fields(transfer, 'transaction at from to' + (' scope' if 'scope' in transfer else ''))
                if 'scope' in transfer:
                    scope = transfer['scope']
                    if not isinstance(scope, dict):
                        raise ValueError('invalid ownership scope')
                    if scope.get('kind') == 'taxable_pool_carry':
                        fields(scope, 'kind')
                    elif scope.get('kind') == 'observed_account_retitle':
                        fields(scope, 'kind account')
                        if scope['account'] not in non_taxable:
                            raise ValueError('retitle outside observed custody')
                    else:
                        raise ValueError('unknown ownership scope')
                transaction(transfer['transaction'])
                identity(transfer['from'])
                identity(transfer['to'])
                if transfer['from'] == transfer['to'] or not observed <= day(transfer['at']) <= end:
                    raise ValueError('invalid ownership transfer')
                recorded.append(transfer['transaction'])
            if recorded != model['ownership_changes']:
                raise ValueError('ownership record sequence differs')
        for name, rows in (('acquisitions', model['acquisitions']),
                           ('closing_positions', model['closing_positions']), ('reported', window['reported'])):
            if not isinstance(rows, list):
                raise ValueError('invalid observation records')
            seen = set()
            for row in rows:
                common = 'member account native_units property_shares '
                # Lineage fields: each acquisition's shares still held by its
                # own lots, and each closing lot's origin.
                lineage = {'acquisitions': 'held', 'closing_positions': 'origin',
                           'reported': 'lot held'}[name]
                fields(row, common + {'acquisitions':'transaction at lot',
                    'closing_positions':'lot', 'reported':'trade_id at'}[name]
                    + (' ' + lineage if lineage.split()[-1] in row else ''))
                for key in ('member', 'account') + (('lot',) if name != 'reported' or 'lot' in row else ()):
                    identity(row[key])
                if 'held' in row:
                    held(row['held'], row['property_shares'])
                if row.get('origin') is not None:
                    identity(row['origin'])
                if row['account'] not in accounts:
                    raise ValueError('record outside declared accounts')
                for key in ('native_units', 'property_shares'):
                    quantity(row[key])
                if name != 'closing_positions':
                    at = day(row['at'])
                    if not start <= at <= end or (name == 'reported' and at > checkpoint) or (name == 'acquisitions' and at < observed):
                        raise ValueError('acquisition outside observation interval')
                if name == 'acquisitions':
                    transaction(row['transaction'])
                    if row['transaction'] > closing['After']:
                        raise ValueError('acquisition after closing')
                    key = row['transaction']
                elif name == 'reported':
                    if not isinstance(row['trade_id'], str) or not row['trade_id']:
                        raise ValueError('missing reported transaction')
                    key = (row['account'], row['trade_id'])
                else:
                    key = (row['account'], row['lot'])
                if key in seen:
                    raise ValueError('duplicate observation')
                seen.add(key)
        # Prefixes use the same coverage validator as missing-history diagnostics.
        from .execution_tax import canadian_history_gaps
        prefixes = window['prefixes']
        if not isinstance(prefixes, dict) or set(prefixes) != (set(accounts) if start <= checkpoint else set()):
            raise ValueError('incomplete prefix roster')
        for account, prefix in prefixes.items():
            fields(prefix, 'report gaps')
            if not isinstance(prefix['gaps'], list):
                raise ValueError('invalid coverage gaps')
            if prefix['gaps']:
                canadian_history_gaps(dict(diagnostic, reason='incomplete_replacement_evidence',
                    missing_history=dict(requested_from=model['requested_from'], through=model['through'],
                        checkpoint=model['checkpoint_date'], accounts={account:prefix})))
            else:
                report = prefix['report']
                fields(report, 'from through statement_sha256 positions_sha256')
                if not day(report['from']) <= start <= checkpoint <= day(report['through']):
                    raise ValueError('incomplete report labeled complete')
                for key in ('statement_sha256', 'positions_sha256'):
                    raw = report[key]
                    if not isinstance(raw, str) or len(raw) != 64 or any(c not in '0123456789abcdef' for c in raw):
                        raise ValueError('invalid report identity')
    except (KeyError, TypeError, ValueError, AttributeError, InvalidOperation) as error:
        raise ValueError('Native execution tax evidence has an invalid blocker basis window') from error
