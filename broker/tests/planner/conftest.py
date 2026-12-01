"""Synthetic development defaults; private validation is explicitly selected."""

import os
from src.planner.runtime import config_dir

import pytest


@pytest.fixture(autouse=True)
def temporary_runtime_state(tmp_path, monkeypatch):
    if os.environ.get('IBKR_PRIVATE_VALIDATION') != '1':
        monkeypatch.setenv('IBKR_TRANSITION_STATE_DIR', str(tmp_path/'broker-state'))
        monkeypatch.setenv('MERRILLFRONT_MODE', 'private')

from src.planner.config import ConfigBundle, load_all
from src.planner.facts import FactsUnavailable


def load_live_bundle_or_skip() -> ConfigBundle:
    if os.environ.get('IBKR_PRIVATE_VALIDATION') != '1':
        pytest.skip('Private validation requires explicit IBKR_PRIVATE_VALIDATION=1 and runtime paths')
    # Once requested, absent or invalid private evidence is a failure rather
    # than a skipped validation that could authorize promotion accidentally.
    return load_all(config_dir())


@pytest.fixture(scope="session")
def live_bundle() -> ConfigBundle:
    return load_live_bundle_or_skip()
