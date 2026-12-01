"""Validate a native conditional-denial range; never compute tax or materiality."""
from decimal import Decimal, InvalidOperation


def validate(diagnostic):
    if 'missing_purchase_bounds' not in diagnostic:
        return
    try:
        bounds = diagnostic['missing_purchase_bounds']
        if (diagnostic['reason'] != 'incomplete_replacement_evidence'
                or 'missing_history' not in diagnostic
                or not isinstance(bounds, dict)
                or set(bounds) != {'scope', 'minimum_denied_nominal_cad',
                                    'maximum_denied_nominal_cad', 'observed_acquisitions'}
                or bounds['scope'] != 'current_recorded_loss_and_closing_ownership_only'):
            raise ValueError('wrong conditional scope')
        keys = ['minimum_denied_nominal_cad', 'maximum_denied_nominal_cad', 'observed_acquisitions']
        if any(not isinstance(bounds[k], str) for k in keys):
            raise ValueError('native exact quantities required')
        minimum, maximum, observed = (Decimal(bounds[k]) for k in keys)
        gain = Decimal(diagnostic['source']['gain'])
        if (any(not v.is_finite() for v in (minimum, maximum, observed, gain))
                or gain >= 0 or not 0 <= minimum <= maximum <= gain.copy_negate() or observed < 0):
            raise ValueError('invalid conditional range')
    except (KeyError, ValueError, TypeError, InvalidOperation, AttributeError) as error:
        raise ValueError('Native execution tax evidence has invalid missing-purchase bounds') from error
