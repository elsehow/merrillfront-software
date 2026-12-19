"""Synthetic development defaults; private validation is explicitly selected."""

import os
from src.planner.runtime import config_dir

import pytest


@pytest.fixture(autouse=True)
def private_mode(monkeypatch):
    if os.environ.get('IBKR_PRIVATE_VALIDATION') != '1':
        monkeypatch.setenv('MERRILLFRONT_MODE', 'private')

from types import SimpleNamespace

from src.planner.config import load_config
from src.planner.facts import FactsUnavailable
from src.planner.tax import load_tax_profile


def load_live_bundle_or_skip():
    if os.environ.get('IBKR_PRIVATE_VALIDATION') != '1':
        pytest.skip('Private validation requires explicit IBKR_PRIVATE_VALIDATION=1 and runtime paths')
    # Once requested, absent or invalid private evidence is a failure rather
    # than a skipped validation that could authorize promotion accidentally.
    directory = config_dir()
    config = load_config(directory / "config.yaml")
    return SimpleNamespace(config=config, tax_profile=load_tax_profile(directory / "tax_profile.yaml", config.facts))


@pytest.fixture(scope="session")
def live_bundle():
    return load_live_bundle_or_skip()
