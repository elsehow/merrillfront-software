"""Transport frozen identities to the native model and order review.

The policy is opt-in. Its band is a user-supplied feasibility mandate, not an
invented dollar value for company tracking error or a new welfare score.
"""
from dataclasses import asdict, dataclass
from datetime import date
from decimal import Decimal
import hashlib
import json
from pathlib import Path


from ..composition import marked_holdings
from .. import clock
from ..merrillfront_trades import module
from ..runtime import mode


@dataclass(frozen=True)
class CompositionPolicy:
    bundle: dict
    direct_rows: list
    allocation: dict
    security_classes: dict[str, str]
    binary: Path
    today: date
    max_company_drift_weight: str
    target_basis: str
    identity_basis: str
    target_fund: str = 'VT'
    security_master: dict | None = None
    # Explicitly scoped, frozen other accounts. Never available to fund trades.
    additional_holdings: tuple = ()
    # Explicit policy choice; None keeps complete-coverage behavior.
    max_unidentified_weight: str | None = None
    economic_reviews: dict | None = None
    economic_authorities: dict | None = None
    economic_evidence_root: str | None = None
    economic_max_age_days: int = 7
    # Offline invented analysis only. Never accepted through application config.
    analysis_scenario: dict | None = None
    # Explicit owner limit on a fund share outside its published, weighted stocks
    # that may be ignored; None normalizes no held fund and tolerates no gap.
    max_ignored_fund_weight: str | None = None
    # Held symbols explicitly accepted without a source: counted wholly as
    # unidentified stock, so they need max_unidentified_weight to be admitted.
    unsourced_as_unidentified: tuple = ()


def configured_policy(config):
    """Read only an explicitly configured frozen packet, never fetch sources."""
    if getattr(config, 'composition_policy_path', None) is None:
        return None
    from ..runtime import location
    raw = json.loads(config.composition_policy_path.read_text())
    if not isinstance(raw, dict):
        raise ValueError('Composition policy must be an object')
    # Installation chooses the executable; data cannot select a program to run.
    forbidden = {'binary', 'today'} & raw.keys()
    if raw.get('analysis_scenario') is not None:
        forbidden.add('analysis_scenario')
    if forbidden:
        raise ValueError('Composition policy cannot set binary, evaluation date or an analysis scenario')
    try:
        return CompositionPolicy(**raw, binary=location('MERRILLFRONT_BIN_DIR') / 'finplan', today=clock.today())
    except TypeError as error:
        raise ValueError('Invalid composition policy fields: ' + str(error)) from error


def policy_id(policy):
    if policy is None:
        return None
    return _digest(dict(policy=asdict(policy), engine_id=hashlib.sha256(policy.binary.read_bytes()).hexdigest()))


def _digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, default=str,
                                     allow_nan=False).encode()).hexdigest()


def _source(portfolio):
    return _digest(asdict(portfolio))


def _trades(plan):
    return ([dict(symbol=s.symbol, delta_usd=str(-Decimal(str(s.market_value)))) for s in plan.sells]
            + [dict(symbol=b.symbol, delta_usd=str(b.dollars)) for b in plan.buys])


def _plan_id(plan):
    return _digest(dict(sells=[asdict(s) for s in plan.sells], buys=[asdict(b) for b in plan.buys],
                        transaction_cost=plan.transaction_cost))


def prepare(policy, inputs, problem):
    transport = module('composition')
    warning_findings = []
    if inputs.minimum_turnover:
        warning_findings.append(dict(code='minimum_turnover_objective', scope='proposal'))
    if all(getattr(inputs.config, key) == 0 for key in ('commission_per_share', 'min_commission', 'estimated_spread_pct')):
        warning_findings.append(dict(code='costs_omitted', scope='proposal'))
    if inputs.joint_tax is None and inputs.config.tax_rates.short_term == 0 and inputs.config.tax_rates.long_term == 0:
        warning_findings.append(dict(code='taxes_omitted', scope='proposal'))
    if policy.identity_basis not in ('identifiers_only_v1', 'security_master_v1'):
        raise ValueError('Optimizer requires verified identity policy')
    if (policy.today != clock.today() or inputs.portfolio.export_date is None
            or not 0 <= (policy.today - inputs.portfolio.export_date).days <= inputs.config.max_data_staleness_days):
        raise ValueError('Composition evaluation date or portfolio valuation date is stale')
    symbols = {lot.symbol for lot in inputs.portfolio.lots} | set(problem.buy_sym_idx)
    for symbol in symbols:
        weights = inputs.mapping.get_exposure(symbol)
        bond = weights.get('Bonds', Decimal(0))
        # Do not silently squeeze balanced funds into a pure equity/bond model.
        if bond not in (Decimal(0), Decimal(1)) or weights.get('Cash', 0):
            raise ValueError('Mixed equity/bond/cash composition is unsupported: ' + symbol)
        allowed = ('Bond',) if bond == 1 else ('Equity', 'Reit')
        if policy.security_classes.get(symbol) not in allowed:
            raise ValueError('Optimizer and native security classifications differ: ' + symbol)
    holdings = marked_holdings([inputs.portfolio], policy.security_classes) + list(policy.additional_holdings)
    instruments = {s: policy.security_classes[s] for s in symbols}
    for holding in policy.additional_holdings:
        if holding['asset_class'] != 'Cash':
            previous = instruments.setdefault(holding['symbol'], holding['asset_class'])
            if previous != holding['asset_class']:
                raise ValueError('Additional account classification conflict')
    if policy.analysis_scenario is not None:
        if mode() != 'demo':
            raise ValueError('Approximation scenario requires explicit demo mode')
        source = policy.analysis_scenario
        request = dict(projection=dict(schema_version=2, composition_id=_digest(source),
            book=dict(funds={},direct=source['direct']), target_fund=policy.target_fund,
            target_basis='published_stock_only_v1',allocation=policy.allocation,holdings=holdings),
            instruments=instruments,max_company_drift_weight=policy.max_company_drift_weight)
        scenario, _ = transport._invoke(dict(template=request, stock_rows=source['stock_rows'],
            assumptions=source['assumptions']), policy.binary, 'composition-scenario')
        request = scenario['model_request']
        from tools.trades.rebalance_warnings import context
        warning_context = context({}, evaluated_on=policy.today, identity_basis=policy.identity_basis,
            analysis_only=True, assumptions=source['assumptions'])
        frozen = dict(warning_context=warning_context, kind='conditional_physical_stock_scenario', evaluated_on=policy.today.isoformat(),
            request=request['projection'], scenario=scenario, recommendation_eligible=False)
        model, engine_id = transport._invoke(request, policy.binary, 'composition-optimizer')
        return dict(warning_findings=warning_findings, inputs=frozen,request=request,model=model,engine_id=engine_id,policy_id=policy_id(policy),
            binary=str(Path(policy.binary).resolve()),source_id=_source(inputs.portfolio),analysis_only=True)
    frozen = transport.prepare(policy.bundle, holdings, policy.direct_rows, policy.allocation,
        today=policy.today, target_fund=policy.target_fund, target_basis=policy.target_basis,
        identity_basis=policy.identity_basis, security_master=policy.security_master,
        economic_reviews=policy.economic_reviews, economic_authorities=policy.economic_authorities,
        economic_evidence_root=policy.economic_evidence_root, economic_max_age_days=policy.economic_max_age_days,
        max_ignored_fund_weight=policy.max_ignored_fund_weight,
        unsourced_as_unidentified=policy.unsourced_as_unidentified)
    request = dict(projection=frozen['request'], instruments=instruments,
                   max_company_drift_weight=policy.max_company_drift_weight,
                   max_unidentified_weight=policy.max_unidentified_weight)
    model, engine_id = transport._invoke(request, policy.binary, 'composition-optimizer')
    return dict(warning_findings=warning_findings, inputs=frozen, request=request, model=model, engine_id=engine_id, policy_id=policy_id(policy),
                binary=str(Path(policy.binary).resolve()), source_id=_source(inputs.portfolio))


COMPANY_IDIOSYNCRATIC_VOL = 0.30


def company_risk_coeff(model, config):
    """The search uses a piecewise approximation to company-specific risk."""
    wealth = float(model['before']['portfolio_usd'])
    if wealth <= 0:
        return 0.0
    return (config.risk_aversion / 2.0) * config.drift_duration_years * COMPANY_IDIOSYNCRATIC_VOL ** 2 / wealth


def review(plan, portfolio, packet, *, native_result=None):
    from dataclasses import replace
    if _source(portfolio) != packet['source_id']:
        raise ValueError('Composition source portfolio changed')
    if native_result is None:
        result, engine_id = module('composition')._invoke(dict(model=packet['request'], trades=_trades(plan),
            transaction_cost_usd=str(plan.transaction_cost)), packet['binary'], 'composition-review')
    else:
        result = native_result
        engine_id = hashlib.sha256(Path(packet['binary']).read_bytes()).hexdigest()
    if engine_id != packet['engine_id']:
        raise ValueError('Composition engine changed since constraint compilation')
    if not result['within_band']:
        raise ValueError('Emitted trades breach company drift band: ' + ', '.join(result['violations']))
    from tools.trades.rebalance_warnings import assess, context
    facts = packet['inputs'].get('warning_context') or context({}, identity_basis=None,
        evaluated_on=packet['inputs']['evaluated_on'], analysis_only=packet.get('analysis_only', False))
    findings = list(packet.get('warning_findings', [])) + [dict(code='external_planning_finding', scope='proposal', evidence=dict(message=w))
                for w in plan.planning_warnings]
    diagnostics = assess(facts, binary=packet['binary'], review=result, findings=findings, expected_engine=engine_id)
    evidence = dict(packet=packet, result=result, plan_id=_plan_id(plan),
                    warnings=diagnostics['warnings'], warning_assessment=diagnostics)
    evidence['content_id'] = _digest(evidence)
    return replace(plan, composition_review=evidence)


def validate_review(plan, portfolio, orders=None, *, policy=None):
    """Reject stale evidence after rounding, source edits or trade replacement."""
    evidence = plan.composition_review
    if evidence and evidence['packet'].get('analysis_only'):
        if mode() != 'demo':
            raise ValueError('Conditional approximation cannot be used outside demo analysis')
    if policy is not None and (not evidence or evidence['packet'].get('policy_id') != policy_id(policy)):
        raise ValueError('Composition policy changed; regenerate the proposal')
    if not evidence:
        return
    if (evidence.get('content_id') != _digest({k: v for k, v in evidence.items() if k != 'content_id'})
            or evidence['packet']['source_id'] != _source(portfolio)
            or evidence['plan_id'] != _plan_id(plan)
            or evidence['packet']['inputs']['evaluated_on'] != clock.today().isoformat()
            or hashlib.sha256(Path(evidence['packet']['binary']).read_bytes()).hexdigest() != evidence['packet']['engine_id']
            or not evidence['result']['within_band']):
        raise ValueError('Composition review is stale or invalid; regenerate the proposal')
    admission = evidence.get('packet', {}).get('inputs', {}).get('economic_admission')
    if admission is not None:
        module('composition')
        from tools.facts.economic_ledger import verify_retained
        verify_retained(admission)
    if orders is not None:
        expected = sorted((b.symbol, b.quantity, Decimal(str(b.dollars))) for b in plan.buys)
        actual = sorted((o.symbol, o.shares, o.price * o.shares) for o in orders)
        if expected != actual:
            raise ValueError('Composition review does not match final whole-share orders')
