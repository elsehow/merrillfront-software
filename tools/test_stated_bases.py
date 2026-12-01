"""The basis defaults that disagreed between entry points cannot come back."""
import importlib.util
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location('stated_bases', Path(__file__).with_name('stated_bases.py'))
bases = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bases)


@pytest.mark.parametrize('source', [
    "def prepare(bundle, *, today, target_basis='published_fund'): pass",
    "def inspect(bundle, identity_basis='security_master_v1', unsourced=()): pass",
    "class Policy:\n    bundle: dict\n    identity_basis: str = 'identifiers_only_v1'",
    "basis = portfolio.get('target_basis', 'published_stock_only_v1')",
    "basis = inputs.get('identity_basis', 'provider_and_estimated_v1')",
    "parser.add_argument('--identity-basis', choices=BASES, default='security_master_v1')",
])
def test_each_form_of_the_old_defaults_is_named(source):
    assert bases.defaults(source)


@pytest.mark.parametrize('source', [
    "def prepare(bundle, *, today, target_basis, identity_basis, target_fund='VT'): pass",
    "class Policy:\n    bundle: dict\n    identity_basis: str\n    target_fund: str = 'VT'",
    "basis = inputs.get('identity_basis')",
    "parser.add_argument('--identity-basis', choices=BASES, required=True)",
    "project(bundle, target_basis='published_fund', identity_basis='identifiers_only_v1')",
])
def test_a_stated_basis_is_accepted(source):
    assert bases.defaults(source) == []


def test_the_error_names_the_file_the_line_and_the_fix(tmp_path):
    module = tmp_path / 'shared/tools/trades/invented.py'
    module.parent.mkdir(parents=True)
    module.write_text("\n\ndef project(*, target_basis='published_fund'): pass\n")
    [problem] = bases.violations(tmp_path)
    assert problem.startswith('shared/tools/trades/invented.py:3: target_basis has a default; remove the default')
    assert 'shared/tools/trades/composition.py' in problem


def test_no_entry_point_in_this_repository_defaults_a_basis():
    assert bases.violations(bases.ROOT) == []
