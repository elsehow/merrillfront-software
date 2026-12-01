"""The single assembly of production optimizer inputs from shared household facts.

Both `portfolio plan/export` and the goal-oriented `portfolio rebalance` commands
use these two functions, so a proposal reviewed through either path is built from
the same tax engine, YTD position and joint US/Canadian model.
"""
from dataclasses import replace
import hashlib

from .optimizer import OptimizerInputs


def shared_inputs(portfolio, cfg, mapping, equivalents, target_alloc, config_dir, **overrides):
    """Return (OptimizerInputs, joint tax model, planning warnings)."""
    from .dashboard_data import compute_dividend_view
    from .optimizer.joint_tax import load_joint_tax
    from .shared_basis import shared_us_ytd
    from .tax import load_tax_profile
    from .tax_engine import TaxEngine, load_tax_profile as engine_profile
    if cfg.facts is None:
        raise ValueError('Planning requires shared household facts and native Canadian basis.')
    ytd, warnings = shared_us_ytd(cfg.facts)
    dv = compute_dividend_view(portfolio)
    profile = load_tax_profile(config_dir / 'tax_profile.yaml', cfg.facts)
    model = load_joint_tax(portfolio, cfg, profile, dv.projected_eoy - dv.projected_capital_gains,
                           dv.projected_qualified, ytd, capital_gain_distributions=dv.projected_capital_gains)
    engine = TaxEngine(engine_profile(config_dir / 'tax_profile.yaml', cfg.facts))
    inputs = OptimizerInputs(portfolio, mapping, equivalents, cfg, target_alloc, tax_engine=engine, ytd=ytd,
                             projected_dividends=float(dv.projected_investment_income), joint_tax=model, **overrides)
    return inputs, model, warnings


def attach_shared_review(plan, inputs, model, warnings):
    """Bind the plan to its inputs and add the before-credit country assessment."""
    from .merrillfront_tax import engine_revision
    from .optimizer.joint_tax import assess_joint_plan
    revision = hashlib.sha256(repr((inputs.config, inputs.portfolio, model, engine_revision(),
                                    plan.composition_review)).encode()).hexdigest()
    return replace(plan, source_revision=revision,
                   tax_scenarios=assess_joint_plan(model, plan, inputs.portfolio, inputs.config),
                   planning_warnings=warnings + (model.provenance,))
