"""Tests for the frontend type codegen module.

Locks down the TypeScript .d.ts output format (dataclass/TypedDict to
interface). The frontend reads the generated file verbatim, so silently
changing whitespace or quoting would break the JSDoc inference chain.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional, TypedDict

from web.typegen import (
    python_type_to_ts,
    render_dataclass_ts,
    render_dataclasses_dts,
)


# ---------------------------------------------------------------------------
# TS .d.ts output
# ---------------------------------------------------------------------------

def test_python_type_to_ts_primitives():
    assert python_type_to_ts(str) == "string"
    assert python_type_to_ts(int) == "number"
    assert python_type_to_ts(float) == "number"
    assert python_type_to_ts(bool) == "boolean"


def test_activity_report_marks_statement_only_fields_optional():
    from src.planner.realized_reconciliation import RealizedReconciliation
    out = render_dataclass_ts(RealizedReconciliation)
    assert 'reported_short_term?: number;' in out
    assert 'sale_count: number;' in out


def test_python_type_to_ts_list():
    assert python_type_to_ts(list[str]) == "string[]"
    assert python_type_to_ts(list[int]) == "number[]"


def test_python_type_to_ts_dict_becomes_record():
    assert python_type_to_ts(dict[str, float]) == "Record<string, number>"


def test_python_type_to_ts_optional_becomes_nullable():
    assert python_type_to_ts(Optional[str]) == "string | null"
    assert python_type_to_ts(int | None) == "number | null"


# Module-level fixtures: get_type_hints resolves names against module globals,
# so dataclasses defined inside test functions raise NameError on annotation lookup.

class _Color(str, Enum):
    RED = "red"
    BLUE = "blue"


@dataclass
class _Point:
    x: float
    y: float


@dataclass
class _Account:
    name: str
    balances: list[float]
    owner: Optional[str]


@dataclass
class _Box:
    color: _Color


class _PointTD(TypedDict):
    x: float
    y: float


class _NestedTD(TypedDict):
    point: _PointTD
    label: str


def test_python_type_to_ts_enum_uses_class_name():
    assert python_type_to_ts(_Color) == "_Color"


def test_python_type_to_ts_dataclass_uses_class_name():
    assert python_type_to_ts(_Point) == "_Point"


def test_render_dataclass_ts_simple():
    out = render_dataclass_ts(_Point)
    assert out == (
        "export interface _Point {\n"
        "  x: number;\n"
        "  y: number;\n"
        "}"
    )


def test_render_dataclass_ts_with_optional_and_list():
    out = render_dataclass_ts(_Account)
    assert "name: string;" in out
    assert "balances: number[];" in out
    assert "owner: string | null;" in out


def test_render_dataclass_ts_references_enum_by_name():
    out = render_dataclass_ts(_Box)
    assert "color: _Color;" in out


def test_render_dataclasses_dts_emits_interfaces():
    out = render_dataclasses_dts([_Point, _Account])
    assert out.startswith("// Auto-generated")
    assert "export interface _Point {" in out
    assert "x: number;" in out
    assert "export interface _Account {" in out
    assert "balances: number[];" in out
    assert out.endswith("\n")


def test_render_typeddict_ts_simple():
    """TypedDict renders identically to a same-shape dataclass."""
    out = render_dataclass_ts(_PointTD)
    assert out == (
        "export interface _PointTD {\n"
        "  x: number;\n"
        "  y: number;\n"
        "}"
    )


def test_render_typeddict_references_other_typeddict():
    out = render_dataclass_ts(_NestedTD)
    assert "point: _PointTD;" in out
    assert "label: string;" in out


def test_python_type_to_ts_typeddict_uses_class_name():
    assert python_type_to_ts(_PointTD) == "_PointTD"


def test_python_type_to_ts_literal_string_union():
    from typing import Literal
    assert python_type_to_ts(Literal["a", "b", "c"]) == "'a' | 'b' | 'c'"
