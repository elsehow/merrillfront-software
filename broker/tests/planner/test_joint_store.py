"""Retained broker objects are written as strict JSON with exact decimals."""
from decimal import Decimal as D
import json

import pytest

from src.planner import joint_store as store


def test_decimals_are_written_exactly_and_nonfinite_or_unsupported_values_are_refused():
    exact = D('1.01234567890123456789')
    assert json.loads(json.dumps({'limit': exact}, default=store.decimal_json, allow_nan=False)) == {
        'limit': {'$decimal': '1.01234567890123456789'}}
    for value in (D('NaN'), D('Infinity'), object()):
        with pytest.raises(TypeError, match='nonfinite'):
            json.dumps(value, default=store.decimal_json)
