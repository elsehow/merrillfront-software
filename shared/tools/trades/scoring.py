"""Migration errors for the retired single-policy household scorer.

The implementation lives in native_coordinator/native_jobs. These old entry
points remain only so broker callers get an explicit migration error rather
than loading a second scorer or reusing an obsolete recommendation.
"""
from pathlib import Path

# Retained for older broker integrations that configure this module directly.
ROOT = Path(__file__).resolve().parents[2]


def require_conditional_transport(profile=None):
    raise ValueError('Legacy household scoring is retired. Use the shared selected-life '
                     'conditional coordinator in tools.trades.native_coordinator.')


def identity(plan_path):
    require_conditional_transport()


def ensure_current(result, plan_path):
    require_conditional_transport()


def evaluate(request, plan_path, paths=64, seed=42, residual_scale=1.0, reference="hold", rank=False):
    require_conditional_transport()
