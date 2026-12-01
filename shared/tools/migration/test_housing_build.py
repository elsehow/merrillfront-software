"""Restricted housing data cannot leak into an invented development build."""
import os
from pathlib import Path
import subprocess
import tomllib

import pytest


@pytest.fixture(scope='module')
def build_script(tmp_path_factory):
    root = tmp_path_factory.mktemp('housing-build-boundary')
    source = Path(__file__).resolve().parents[2]/'crates/home-cost/build.rs'
    executable = root/'build-housing'
    subprocess.run(['rustc', '--edition=2024', str(source), '-o', str(executable)], check=True)
    return executable


def run(build_script, tmp_path, **settings):
    output = tmp_path/'output'
    output.mkdir()
    env = {k:v for k,v in os.environ.items() if k in ('PATH','TMPDIR','LANG')}
    env.update(OUT_DIR=str(output), **settings)
    result = subprocess.run([str(build_script)], env=env, cwd=tmp_path, capture_output=True, text=True)
    return result, output


def test_invented_housing_never_reads_private_location(build_script, tmp_path):
    result, output = run(build_script, tmp_path, CARGO_FEATURE_SYNTHETIC_DATA='1',
                         MERRILLFRONT_HOUSING_DATA_DIR='/nonexistent/private-housing')
    assert result.returncode == 0
    table = tomllib.loads((output/'snapshot.toml').read_text())
    assert table['meta']['source'].startswith('SYNTHETIC')
    row = next(r for r in table['price'] if r['neighbourhood']=='example_town'
               and r['property_type']=='detached' and r['bedrooms']==4)
    assert row['quantiles'][1] == {'p':50, 'cad':1000000}
    assert 'private-housing' not in result.stdout


@pytest.mark.parametrize('setting', [None, 'relative'])
def test_private_housing_requires_explicit_absolute_source(build_script, tmp_path, setting):
    settings = {} if setting is None else {'MERRILLFRONT_HOUSING_DATA_DIR':setting}
    result, output = run(build_script, tmp_path, **settings)
    assert result.returncode != 0
    assert not list(output.iterdir())


def test_declared_files_are_embedded_without_cwd_fallback(build_script, tmp_path):
    source = tmp_path/'invented external housing'; source.mkdir()
    for name in ('snapshot.toml','whole_house_rent.toml'):
        (source/name).write_text('# test-only invented input\n')
    result, output = run(build_script, tmp_path, MERRILLFRONT_HOUSING_DATA_DIR=str(source))
    assert result.returncode == 0
    for name in ('snapshot.toml','whole_house_rent.toml'):
        assert (output/name).read_bytes() == (source/name).read_bytes()
