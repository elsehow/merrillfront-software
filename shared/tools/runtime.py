"""Explicit locations for installed software and private/synthetic runtime data.

Importing this module reads no household files, credentials, or working-directory
configuration. Callers select their inputs; missing configuration never falls
back to another checkout or to a demo.
"""
from dataclasses import dataclass
import os
from pathlib import Path
from typing import Mapping


def absolute(value, label):
    if not value or not isinstance(value, (str, os.PathLike)):
        raise ValueError(f'Configure {label} with an absolute path')
    path = Path(value)
    if not path.is_absolute():
        raise ValueError(f'{label} must be an absolute path')
    return path.resolve()


def required_path(key, env=None):
    env = os.environ if env is None else env
    return absolute(env.get(key), key)


def resources():
    """Installed Python resources, never a source/build directory baked in Rust."""
    value = os.environ.get('MERRILLFRONT_APP_ROOT')
    return absolute(value, 'MERRILLFRONT_APP_ROOT') if value else Path(__file__).resolve().parent.parent


def state_dir():
    return required_path('MERRILLFRONT_STATE_DIR')


def plan_path():
    return required_path('MERRILLFRONT_PLAN')


def private_file(key):
    path = required_path(key)
    if not path.is_file():
        raise ValueError(f'{key} does not name an existing file')
    return path


def executable(key, env=None):
    """Preserve a virtualenv interpreter's invocation path, including symlinks."""
    env = os.environ if env is None else env
    absolute(env.get(key), key)  # Validate, but don't substitute its target.
    path = Path(env[key]).absolute()
    if not path.is_file():
        raise ValueError(f'{key} does not name an existing executable')
    return path


def binary(name):
    override = {'finplan': 'MERRILLFRONT_PREVIEW_BIN', 'finplan-tax': 'MERRILLFRONT_TAX_BIN'}.get(name)
    if override and os.environ.get(override):
        return required_path(override)
    return required_path('MERRILLFRONT_BIN_DIR')/name


MODES = ('private', 'demo')


def stated_mode(env=None):
    """The mode this installation declares, or None when it declares none."""
    value = (os.environ if env is None else env).get('MERRILLFRONT_MODE')
    if value is not None and value not in MODES:
        raise ValueError('MERRILLFRONT_MODE must be private or demo')
    return value


def mode(env=None):
    return stated_mode(env) or 'private'


@dataclass(frozen=True)
class Locations:
    app_root: Path
    plan: Path
    state: Path
    binaries: Path
    python: Path
    mode: str

    @classmethod
    def read(cls, env: Mapping[str,str] | None = None):
        env = os.environ if env is None else env
        value = cls(*(required_path(key, env) for key in (
            'MERRILLFRONT_APP_ROOT','MERRILLFRONT_PLAN','MERRILLFRONT_STATE_DIR',
            'MERRILLFRONT_BIN_DIR')), executable('MERRILLFRONT_PYTHON', env), mode(env))
        if not (value.app_root/'tools/runtime.py').is_file():
            raise ValueError('MERRILLFRONT_APP_ROOT lacks installed coordinator resources')
        if not value.plan.is_file() or not value.python.is_file() or not value.binaries.is_dir():
            raise ValueError('Configured plan, Python, or binary directory is missing')
        # Resolve symlinks before checking containment. No production writes or
        # household files belong in immutable application resources.
        if value.plan.is_relative_to(value.app_root) or value.state.is_relative_to(value.app_root):
            raise ValueError('Plan and writable state must be outside installed software')
        if value.app_root.is_relative_to(value.state) or value.plan.is_relative_to(value.state):
            raise ValueError('Writable state must be separate from software and source inputs')
        return value
