"""The build boundary itself must not discover a licensed neighbor."""
import os
from pathlib import Path
import subprocess

import pytest


@pytest.fixture(scope='module')
def build_script(tmp_path_factory):
    root = tmp_path_factory.mktemp('market-build-boundary')
    source = Path(__file__).resolve().parents[2]/'crates/market/build.rs'
    executable = root/'build-market'
    subprocess.run(['rustc', '--edition=2024', str(source), '-o', str(executable)], check=True)
    return executable


def run(build_script, tmp_path, **settings):
    output = tmp_path/'output'
    output.mkdir()
    env = {k:v for k,v in os.environ.items() if k in ('PATH','TMPDIR','LANG')}
    env.update(OUT_DIR=str(output), CARGO_MANIFEST_DIR=str(tmp_path/'absent-source'), **settings)
    result = subprocess.run([str(build_script)], env=env, cwd=tmp_path, capture_output=True, text=True)
    return result, output/'gfd_embedded.rs'


def test_synthetic_build_ignores_even_an_invalid_licensed_location(build_script, tmp_path):
    result, output = run(build_script, tmp_path, CARGO_FEATURE_SYNTHETIC_DATA='1',
                         MERRILLFRONT_LICENSED_GFD_DIR='/nonexistent/private-data',
                         MERRILLFRONT_MARKET_DATA_DIR='/nonexistent/other-market-data')
    assert result.returncode == 0
    assert output.read_text() == 'pub static GFD_EMBEDDED: &[(&str, &str)] = &[];\n'
    assert 'private-data' not in result.stdout
    assert 'other-market-data' not in result.stdout
    assert 'SYNTHETIC' in (output.parent/'snapshot.toml').read_text()
    assert len((output.parent/'v7_series.csv').read_text().splitlines()) == 1858


def test_private_build_fails_without_explicit_absolute_dataset(build_script, tmp_path):
    result, output = run(build_script, tmp_path)
    assert result.returncode != 0 and not output.exists()
    assert 'requires an explicit MERRILLFRONT_LICENSED_GFD_DIR' in result.stderr


def test_private_build_embeds_only_the_declared_directory(build_script, tmp_path):
    data = tmp_path/'invented external observations'; data.mkdir()
    (data/'EXAMPLE.csv').write_text('date,value\n2000-01-01,100\n')
    root = tmp_path/'market inputs'
    names = {
        'crates/market/data/historical_monthly_returns': [
            'v7_series.csv','v7_real_rate_series.csv','v7_inflation_series.csv',
            'v7_empirical_stats_stocks.csv','v7_empirical_stats_bonds.csv',
            'annualized_stats.rs','cape_regression_coefficients.rs'],
        'data/calibration':['snapshot.toml'],
        'data/calibration/yields':['sp500_dividend_yield.csv','treasury_10yr_yield.csv',
                                   'cad_short_rate_real.csv','cad_long_rate_real.csv'],
        'data/calibration/fx':['cad_usd_real.csv'],
        'data/calibration/housing':['jst_developed_housing.csv'],
    }
    for directory, files in names.items():
        (root/directory).mkdir(parents=True)
        for name in files:
            (root/directory/name).write_text('// invented external input\n')
    result, output = run(build_script, tmp_path, MERRILLFRONT_LICENSED_GFD_DIR=str(data),
                         MERRILLFRONT_MARKET_DATA_DIR=str(root))
    assert result.returncode == 0
    assert str(data/'EXAMPLE.csv') in output.read_text()
    assert 'absent-source' not in output.read_text()


def test_private_build_does_not_discover_other_market_data(build_script, tmp_path):
    data = tmp_path/'gfd'; data.mkdir()
    result, output = run(build_script, tmp_path, MERRILLFRONT_LICENSED_GFD_DIR=str(data))
    assert result.returncode != 0 and not output.exists()
    assert 'requires explicit MERRILLFRONT_MARKET_DATA_DIR' in result.stderr


def test_invented_tables_are_reproducible_without_input_directories(build_script, tmp_path):
    a = tmp_path/'a'; a.mkdir()
    b = tmp_path/'b'; b.mkdir()
    ra, oa = run(build_script, a, CARGO_FEATURE_SYNTHETIC_DATA='1')
    rb, ob = run(build_script, b, CARGO_FEATURE_SYNTHETIC_DATA='1')
    assert ra.returncode == rb.returncode == 0
    first = {p.name:p.read_bytes() for p in oa.parent.iterdir()}
    second = {p.name:p.read_bytes() for p in ob.parent.iterdir()}
    assert len(first) == 15 and first == second
