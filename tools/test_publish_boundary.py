"""Replays the mixed-workspace mistake against real Git checkouts.

A software checkout that is also used for private work accumulates personal
documents and data exports at its root, some hidden with .git/info/exclude.
Every file and file name here is invented.
"""
import importlib.util
from pathlib import Path
import subprocess
import sys

import pytest

spec = importlib.util.spec_from_file_location('publish_boundary', Path(__file__).with_name('publish_boundary.py'))
boundary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boundary)

SOFTWARE = {
    '.gitignore': '**/target/\n',
    'README.md': '# Invented\n',
    'shared/crates/sim/src/lib.rs': '// invented\n',
    'shared/tools/land': '#!/bin/sh\n',
    'shared/data/tax/ca/brackets_2026.yaml': 'invented: true\n',
    'shared/spec/Merrillfront/Account.lean': '-- invented\n',
    'shared/spec/lean-toolchain': 'leanprover/lean4:v4.36.0\n',
    'shared/spec/lake-manifest.json': '{"packages": []}\n',
    'broker/package.json': '{}\n',
    'broker/tests/planner/fixtures/positions.csv': 'symbol,quantity\nINVENTED,1\n',
    'docs/remote-development.md': '# Invented\n',
    'tools/check.py': '',
}


def run(root, *command):
    subprocess.run(['git', '-C', str(root), '-c', 'user.name=Invented', '-c', 'user.email=invented@example.invalid',
                    *command], check=True, capture_output=True)


def write(root, files):
    for name, content in files.items():
        path = root/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)


@pytest.fixture
def checkout(tmp_path):
    root = tmp_path/'software'
    root.mkdir()
    run(root, 'init', '-q')
    write(root, SOFTWARE)
    run(root, 'add', '-A')
    run(root, 'commit', '-q', '-m', 'Invented software')
    return root


def test_a_software_only_checkout_is_publishable(checkout):
    assert boundary.tracked_violations(checkout) == []
    assert boundary.checkout_violations(checkout) == []


def test_this_repository_is_publishable():
    assert boundary.tracked_violations(boundary.ROOT) == []


def test_staging_a_mixed_workspace_wholesale_is_refused_file_by_file(checkout):
    mixed = {
        'transactions-20260101000000.csv': 'date,payee,amount\n2026-01-01,Invented,1.00\n',
        'paper-0000000.pdf': '%PDF invented',
        'resume.md': '# Invented person\n',
        'household-notes.md': '# Invented note\n',
        '.setup/tool/archive.tar.gz': 'invented archive',
    }
    write(checkout, mixed)
    run(checkout, 'add', '-A')
    refused = dict(boundary.tracked_violations(checkout))
    assert set(refused) == set(mixed)
    assert all(boundary.PRIVATE_HOME in reason for reason in refused.values())


@pytest.mark.parametrize('name', [
    'broker/src/planner/holdings.csv',
    'shared/tools/facts/flex-report.xml',
    'docs/statement.pdf',
    'broker/static/screenshot.png',
    'shared/state/selection.json',
    'private/notes.md',
])
def test_inputs_and_documents_outside_declared_locations_are_refused(checkout, name):
    write(checkout, {name: 'invented'})
    run(checkout, 'add', '-A')
    assert [path for path, _ in boundary.tracked_violations(checkout)] == [name]


def test_a_landing_refuses_untracked_and_locally_hidden_files(checkout):
    write(checkout, {'transactions-20260101000000.csv': 'invented', 'resume.md': 'invented',
                     'shared/target/debug/finplan': 'build output ignored by the repository'})
    (checkout/'.git/info/exclude').write_text('/resume.md\n')
    assert boundary.tracked_violations(checkout) == []
    refused = dict(boundary.checkout_violations(checkout))
    assert set(refused) == {'transactions-20260101000000.csv', 'resume.md'}
    assert 'info/exclude' in refused['resume.md']
    result = subprocess.run([sys.executable, boundary.__file__, '--root', str(checkout), '--checkout'],
                            capture_output=True, text=True)
    assert result.returncode == 1 and 'publish boundary: resume.md:' in result.stderr
