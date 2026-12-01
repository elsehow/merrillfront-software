"""Migration boundary for the retired fixed-policy trade-search API.

Selected-life policies, exact baskets, scouting and independent confirmation
are coordinated solely by native_coordinator and native_search.
"""
from .scoring import require_conditional_transport


def recommend(request, plan_path, proposals, mandate, paths=64, *, refine=None):
    require_conditional_transport()
