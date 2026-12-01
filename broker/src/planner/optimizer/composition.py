"""Transport frozen identities to native constraints; retain the existing solver.

The policy is opt-in. Its band is a user-supplied feasibility mandate, not an
invented dollar value for company tracking error or a new welfare score.
"""
from dataclasses import asdict, dataclass
from datetime import date
from decimal import Decimal
import hashlib
import json
from pathlib import Path

import cvxpy as cp
from scipy import sparse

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


def _fund_deltas(v, data):
    """Each fund's dollar change as one vector expression over the decisions.

    One sparse coefficient product per decision vector. Adding lot terms one at
    a time builds expression trees as deep as the lot count, which cvxpy cannot
    canonicalize at household scale.
    """
    model = data.composition_model['model']
    symbols = sorted(model['exposures'])
    position = {symbol: i for i, symbol in enumerate(symbols)}
    terms = []

    def add(variable, entries):
        # entries: (symbol, variable index, coefficient); duplicates are summed.
        if variable is None or not entries:
            return
        rows, columns, values = [], [], []
        for symbol, index, coefficient in entries:
            rows.append(position[symbol])
            columns.append(index)
            values.append(coefficient)
        matrix = sparse.coo_matrix((values, (rows, columns)), shape=(len(symbols), variable.shape[0])).tocsr()
        terms.append(matrix @ variable)

    for lots, variable in ((data.etf_loss_lots, v.sell), (data.stk_loss_lots, v.harvest),
                           (data.etf_rebal_lots, v.rebal)):
        add(variable, [(lot.symbol, i, -float(lot.market_value)) for i, lot in enumerate(lots)])
    add(v.consol, [(symbol, data.sym_idx[symbol], -float(lot.market_value))
                   for symbol, info in data.symbol_infos.items() for lot in info.gaining_lots])
    add(v.buy, [(symbol, index, 1.0) for symbol, index in data.buy_sym_idx.items()])
    if not terms:
        return model, symbols, None
    return model, symbols, (cp.sum(terms) if len(terms) > 1 else terms[0])


def constraints(v, data):
    """Encode the native affine exposure rows in the existing variable space."""
    if not data.composition_model:
        return []
    model, symbols, deltas = _fund_deltas(v, data)
    if deltas is None:
        return exposure_constraints(model, {})
    # The dollar solve keeps a rounding margin inside the band: the whole-share
    # fitter checks the full band, and a dollar plan that sits exactly on the
    # band edge cannot survive rounding any buy to whole shares.
    _, risk_cuts = _risk_epigraph(v, data)
    return _vector_constraints(model, symbols, deltas, margin=ROUNDING_MARGIN) + risk_cuts


# Company drift is priced as RISK, the same way the asset-class drift penalty is
# (objective._drift_penalty_coeff): the CRRA certainty-equivalent cost of carrying
# stock-specific (idiosyncratic) risk that VT would have diversified away,
#   cost ($) = (risk_aversion / 2) * drift_duration_years * sigma_idio^2 * sum_i dev_i^2 / W
# with dev_i the company's dollar drift and W the household value. Quadratic on
# purpose: small differences cost almost nothing, concentrated bets cost a lot, so
# the solver trims real bets and leaves small ones rather than paying tax for
# tidiness. Class-level (market/region) risk is already in the class penalty, so
# only the stock-specific part is charged here. The company band stays a hard
# backstop. sigma_idio: residual volatility of a typical large-cap stock after
# market exposure is ~25-35%/yr; 0.30 is the midpoint.
COMPANY_IDIOSYNCRATIC_VOL = 0.30

# Tangent points, as fractions of household value, for the convex piecewise-linear
# under-estimate of the quadratic that keeps the model a MILP for SCIP and HiGHS:
# 0.01% doubling to ~41%. Exact at each point; between neighbouring points a and 2a
# it under-states the cost by at most a quarter of the cost at a (dollars, not
# hundreds, at household scale).
_RISK_TANGENT_FRACTIONS = tuple(1e-4 * 2 ** k for k in range(13))

_RISK_EPIGRAPHS = {}


def company_risk_coeff(model, config):
    """Dollar coefficient on sum_i dev_i^2 (see COMPANY_IDIOSYNCRATIC_VOL)."""
    wealth = float(model['before']['portfolio_usd'])
    if wealth <= 0:
        return 0.0
    return (config.risk_aversion / 2.0) * config.drift_duration_years * COMPANY_IDIOSYNCRATIC_VOL ** 2 / wealth


def _drift_bounds(model, companies, data):
    """Outer bounds solely for removing company-risk tangents dominated by zero."""
    import numpy as np
    from .constraints import _buy_big_m

    config = data.config
    if not data.classes or min(config.buy_limit_buffer, config.min_commission,
                               config.estimated_spread_pct, config.commission_per_share) < 0:
        return np.full(len(companies), -np.inf), np.full(len(companies), np.inf)
    before = model['before']['companies']
    lower = np.array([float(before.get(c, {}).get('drift_usd', 0)) for c in companies])
    upper = lower.copy()
    indices = {company: i for i, company in enumerate(companies)}
    # Overcounting a lot available via two sale decisions merely widens the interval.
    sales = {}
    for lots in (data.etf_loss_lots, data.stk_loss_lots, data.etf_rebal_lots,
                 *(info.gaining_lots for info in data.symbol_infos.values())):
        for lot in lots:
            sales[lot.symbol] = sales.get(lot.symbol, 0.) + float(lot.market_value)
    max_buy = _buy_big_m(data)
    min_weight = np.zeros(len(companies))
    max_weight = np.zeros(len(companies))
    for symbol, exposures in model['exposures'].items():
        for company, weight in exposures.items():
            i, w = indices[company], float(weight)
            sale_delta = -sales.get(symbol, 0.) * w
            lower[i] += min(0., sale_delta)
            upper[i] += max(0., sale_delta)
            if symbol in data.buy_sym_idx:
                min_weight[i] = min(min_weight[i], w)
                max_weight[i] = max(max_weight[i], w)
    # C10 bounds total buying power. Each company can receive at most that
    # amount times its largest buy weight; signed exposures work on both sides.
    return lower + max_buy * min_weight - 1., upper + max_buy * max_weight + 1.


def _risk_epigraph(v, data):
    """Epigraph variable t >= coeff*dev^2 (tangent cuts), created once per problem."""
    key = id(v)
    cached = _RISK_EPIGRAPHS.get(key)
    if cached is not None and cached[0] is v:
        return cached[1], []
    model, symbols, deltas = _fund_deltas(v, data)
    coeff = company_risk_coeff(model, data.config)
    if deltas is None or coeff <= 0:  # no decision moves a company: constant cost
        _RISK_EPIGRAPHS[key] = (v, None)
        return None, []
    rows, companies = _company_rows(model, symbols, deltas)
    # One equality materializes the drift vector; the cuts then touch only it.
    drift = cp.Variable(len(companies), name='company_drift')
    t = cp.Variable(len(companies), nonneg=True, name='company_risk')
    cuts = [drift == rows]
    wealth = float(model['before']['portfolio_usd'])
    lower, upper = _drift_bounds(model, companies, data)
    for point in (f * wealth for f in _RISK_TANGENT_FRACTIONS):
        for x0 in (point, -point):
            # A tangent below zero throughout the reachable interval is already
            # enforced by t >= 0. Removing those rows preserves the same MILP.
            active = upper >= x0 / 2 if x0 > 0 else lower <= x0 / 2
            if active.any():
                cuts.append(t[active] >= (2 * coeff * x0) * drift[active] - coeff * x0 * x0)
    _RISK_EPIGRAPHS.clear()  # one live problem at a time
    _RISK_EPIGRAPHS[key] = (v, t)
    return t, cuts


def drift_penalty(v, data):
    """Objective term: certainty-equivalent cost of company-specific drift."""
    if not data.composition_model:
        return []
    t, cuts = _risk_epigraph(v, data)
    if cuts:
        raise RuntimeError('company risk cuts must be added by composition.constraints first')
    return [] if t is None else [cp.sum(t)]


def exposure_constraints(model, deltas):
    """Same native rows for the dollar solve and existing whole-share fitter.

    ``deltas`` maps fund symbols to scalar dollar-change expressions.
    """
    symbols = sorted(deltas)
    if not symbols:
        return _vector_constraints(model, [], None)
    vector = cp.hstack([cp.reshape(deltas[s], (1,), order='F') for s in symbols])
    return _vector_constraints(model, symbols, vector)


ROUNDING_MARGIN = 0.01  # fraction of the band reserved for whole-share rounding


def _company_rows(model, symbols, deltas):
    """Company drift after trades: before + W @ deltas (vector), and the weights."""
    import numpy as np
    companies = sorted(set(model['before']['companies'])
                       | {c for exposures in model['exposures'].values() for c in exposures})
    row_of = {company: i for i, company in enumerate(companies)}
    before = np.zeros(len(companies))
    for company, row in model['before']['companies'].items():
        before[row_of[company]] = float(row['drift_usd'])
    column = {symbol: j for j, symbol in enumerate(symbols)}
    rows, columns, values = [], [], []
    for symbol, exposures in model['exposures'].items():
        if symbol not in column:
            continue
        for company, weight in exposures.items():
            rows.append(row_of[company])
            columns.append(column[symbol])
            values.append(float(weight))
    company_rows = cp.Constant(before)
    if deltas is not None and values:
        weights = sparse.coo_matrix((values, (rows, columns)), shape=(len(companies), len(symbols))).tocsr()
        company_rows = company_rows + weights @ deltas
    return company_rows, companies


def _vector_constraints(model, symbols, deltas, margin=0.0):
    """Company rows as before + W @ deltas, bounded by the band (vectorized)."""
    import numpy as np
    company_rows, _ = _company_rows(model, symbols, deltas)
    band = float(model['band_usd']) * (1 - margin)
    bounds = model.get('uncertainty')
    if bounds is None:
        return [company_rows <= band, company_rows >= -band]
    actual = cp.Constant(float(bounds['actual_usd']))
    if deltas is not None:
        coefficients = np.array([float(bounds['instrument_weights'].get(s, 0)) for s in symbols])
        if coefficients.any():
            actual = actual + coefficients @ deltas
    target = float(bounds['target_usd'])
    return [actual >= 0, actual <= float(bounds['maximum_usd']), actual <= band, cp.Constant(target) <= band,
            company_rows + actual <= band, company_rows - target >= -band]


def review(plan, portfolio, packet):
    from dataclasses import replace
    if _source(portfolio) != packet['source_id']:
        raise ValueError('Composition source portfolio changed')
    result, engine_id = module('composition')._invoke(dict(model=packet['request'], trades=_trades(plan),
        transaction_cost_usd=str(plan.transaction_cost)), packet['binary'], 'composition-review')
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
