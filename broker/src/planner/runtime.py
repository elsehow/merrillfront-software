"""Installation locations; no checkout, cwd, or household discovery."""
import os
from pathlib import Path


MODES = ('private', 'demo')


def stated_mode(env=None):
    """The mode this installation declares, or None when it declares none."""
    value = (os.environ if env is None else env).get('MERRILLFRONT_MODE')
    if value is not None and value not in MODES:
        raise ValueError('MERRILLFRONT_MODE must be private or demo')
    return value


def mode(env=None):
    return stated_mode(env) or 'private'


def location(key):
    value = os.environ.get(key)
    if not value or not Path(value).is_absolute():
        raise ValueError(f'Configure {key} with an absolute path')
    return Path(value).resolve()


def executable(key):
    location(key)  # Validate without replacing a virtualenv symlink at invocation.
    path = Path(os.environ[key]).absolute()
    if not path.is_file():
        raise ValueError(f'{key} must name an existing executable')
    return path


def resources():
    return location('MERRILLFRONT_APP_ROOT')


def state_dir():
    path = location('IBKR_TRANSITION_STATE_DIR')
    software = Path(__file__).resolve().parents[2]
    roots = [software]
    if os.environ.get('MERRILLFRONT_APP_ROOT'):
        roots.append(location('MERRILLFRONT_APP_ROOT'))
    if any(path.is_relative_to(root) or root.is_relative_to(path) for root in roots):
        raise ValueError('IBKR state must be separate from both installed applications')
    for key in ('IBKR_TRANSITION_CONFIG', 'MERRILLFRONT_PLAN'):
        if os.environ.get(key) and location(key).is_relative_to(path):
            raise ValueError('IBKR state must not contain source inputs')
    return path


def config_dir():
    path = location('IBKR_TRANSITION_CONFIG')
    if path.name != 'config.yaml' or not path.is_file():
        raise ValueError('IBKR_TRANSITION_CONFIG must name an existing config.yaml')
    software = Path(__file__).resolve().parents[2]
    if path.is_relative_to(software):
        raise ValueError('IBKR configuration must be outside installed software')
    return path.parent
