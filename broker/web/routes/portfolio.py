"""Portfolio endpoints: portfolio snapshot, allocation, tax, optimizer, basket-CSV downloads."""

from __future__ import annotations

import csv
import io
import os
from decimal import Decimal

from flask import Blueprint, Response, jsonify, request

from src.planner.views import (
    _aggregate_sells_from_plan,
    format_allocation,
    format_moves,
    format_portfolio,
    format_tax,
)

from web import state

bp = Blueprint("portfolio", __name__)


def _parse_target_args() -> tuple[str, dict[str, Decimal], float]:
    """Parse the allocation for the single production plan.

    Targets are named blocks under `allocations` in config.yaml;
    `default_allocation` picks the one used when ?target= is absent.

    Returns (target_name, target, zero legacy bonus).
    """
    if float(request.args.get("simplification", 0)) != 0:
        raise ValueError("Simplification bonuses are retired; request the recommended plan without a bonus")
    target_name = request.args.get("target") or state.CONFIG.default_allocation or ""
    if state.CONFIG.default_allocation == 'merrillfront':
        if target_name != 'merrillfront':
            raise ValueError('The production target comes from Merrillfront Plan; named allocation overrides are disabled')
        from src.planner.plan_allocation import target, weights
        receipt=target(state._get_state().portfolio,state.CONFIG,state.MAPPING)
        if not receipt.get('allocation_id'):
            raise ValueError(receipt.get('reason') or 'A shared household recommendation is required. Open Merrillfront Optimize.')
        expected=request.args.get('allocation_id')
        if expected and expected!=receipt['allocation_id']:
            raise ValueError('The displayed allocation changed. Refresh Optimize before continuing.')
        return 'merrillfront:'+receipt['allocation_id'], weights(receipt), 0.0
    return target_name, state.CONFIG.allocations.get(target_name, {}), 0.0


@bp.get('/api/optimizer/allocation-snapshot')
def api_allocation_snapshot():
    from src.planner.plan_allocation import snapshot
    return jsonify(snapshot(state._get_state().portfolio,state.CONFIG,state.MAPPING))



def _basket_csv(rows: list[list], filename: str) -> Response:
    """Build a CSV response for IBKR Basket Trader."""
    buf = io.StringIO()
    writer = csv.writer(buf)
    writer.writerow([
        "Action", "Quantity", "Symbol", "SecType", "Exchange",
        "Currency", "TimeInForce", "OrderType", "LmtPrice",
    ])
    for row in rows:
        writer.writerow(row)
    return Response(
        buf.getvalue(),
        mimetype="text/csv",
        headers={"Content-Disposition": f"attachment; filename={filename}"},
    )


@bp.route("/api/portfolio")
def api_portfolio():
    s = state._get_state()
    return jsonify(format_portfolio(s.portfolio, s.hist_values, s.loaded_at, s.ytd_activity))


@bp.route("/api/allocation")
def api_allocation():
    s = state._get_state()
    _, target, _ = _parse_target_args()
    return jsonify(format_allocation(s.portfolio, state.MAPPING, target))


@bp.route("/api/tax")
def api_tax():
    s = state._get_state()
    dv = state._get_dividend_view(s)
    return jsonify(format_tax(state.TAX_PROFILE, s.portfolio, state.CONFIG, dv,
                              ytd=s.ytd, acb_reset=state.ACB_RESET,
                              corporate_actions=state.CORPORATE_ACTIONS))


@bp.route("/api/optimizer")
def api_optimizer():
    s = state._get_state()
    target_name, target, simplification = _parse_target_args()
    opt = state._get_opt(s, target_name, target, simplification)
    from datetime import date
    from src.planner import clock

    as_of_str = request.args.get("as_of")
    as_of = date.fromisoformat(as_of_str) if as_of_str else clock.today()
    return jsonify(format_moves(
        opt.plan, s.portfolio, opt.buy_orders, state.MAPPING, state.CONFIG,
        ytd=s.ytd, equivalents=state.EQUIVALENTS, as_of=as_of,
        acb_reset=state.ACB_RESET,
        corporate_actions=state.CORPORATE_ACTIONS,
    ))


@bp.route("/api/optimizer/household-comparison")
def api_household_comparison():
    """Exact opening trades through the shared household score + goal-diff."""
    import hashlib
    from src.planner.optimizer.joint_tax import load_joint_tax
    from src.planner.household_scoring import make_request, evaluate

    paths = int(request.args.get('n_paths', 64))
    seed = int(request.args.get('seed', 42))
    if not 2 <= paths <= 256 or not 0 <= seed < 2**64-paths:
        raise ValueError('Household comparison requires 2–256 paths and a valid seed')
    as_of = state.clock.today().isoformat()
    if request.args.get('as_of', as_of) != as_of:
        raise ValueError('Household scoring requires today’s opening snapshot; historical trade previews are not supported')
    s = state._get_state()
    name, target, _ = _parse_target_args()
    if not target:
        raise ValueError('Unknown target allocation')
    opt = state._get_opt(s, name, target, 0.0)
    if opt.plan.solver_status != 'optimal':
        raise ValueError('The finalized plan must be optimal before household scoring')
    facts = state.CONFIG.facts
    if facts is None:
        raise ValueError('A shared household plan is required')
    dv = state._get_dividend_view(s)
    model = load_joint_tax(s.portfolio, state.CONFIG, state.TAX_PROFILE,
        dv.projected_eoy-dv.projected_capital_gains, dv.projected_qualified, s.ytd,
        capital_gain_distributions=dv.projected_capital_gains)
    if model is None:
        raise ValueError('Native tax bases are required for household scoring')
    revision = hashlib.sha256(repr((s.csv_mtimes, s.portfolio.price_as_of)).encode()).hexdigest()
    payload = make_request(s.portfolio, model, {'plan': opt.plan},
        facts.account, as_of, revision)
    result = evaluate(payload, facts.plan_path, paths, seed)
    result['tax_costs'] = opt.plan.tax_scenarios
    if state._state is not s or state._csv_mtimes() != s.csv_mtimes:
        raise ValueError('Household or brokerage inputs changed during scoring; rerun comparison')
    return jsonify(result)


@bp.route("/api/optimizer/household-search", methods=["POST"])
def api_household_search():
    """Build executable proposals, rank natively, publish one validated plan."""
    if os.environ.get('MERRILLFRONT_NATIVE_EVALUATION'):
        return jsonify(error='Use the shared native household search in Merrillfront Optimize.'), 409
    import hashlib
    from dataclasses import replace
    from src.planner.household_scoring import make_request
    from src.planner.household_search import build_candidates, make_mandate, score_candidates, add_lot_neighbors

    paths = int(request.args.get('n_paths', 64))
    if not 2 <= paths <= 256:
        raise ValueError('Household search requires 2–256 shared paths')
    as_of = state.clock.today().isoformat()
    if request.args.get('as_of', as_of) != as_of:
        raise ValueError('Household search requires today’s opening snapshot')
    s = state._get_state()
    name, target, _ = _parse_target_args()
    if not target or state.CONFIG.facts is None:
        raise ValueError('A shared household plan and target allocation are required')
    facts = state.CONFIG.facts
    with state._optimizer_lock:
        inputs = state._optimizer_inputs(s, target)
        if inputs.joint_tax is None:
            raise ValueError('Native tax bases are required for household scoring')
        # Use the established production planner, bypassing any experimental
        # selection cached by an earlier search. Keep its exact finalized trades.
        baseline = state._compute_opt(s, name, target, 0.0)
        plans, orders, proposals = build_candidates(
            inputs, baseline=(baseline.plan, baseline.buy_orders))
    revision = hashlib.sha256(repr((s.csv_mtimes, s.portfolio.lots, s.portfolio.cash,
        s.portfolio.price_as_of, name, target)).encode()).hexdigest()
    payload = make_request(s.portfolio, inputs.joint_tax, plans, facts.account, as_of, revision)
    add_lot_neighbors(inputs, plans, orders, proposals, payload)
    payload = make_request(s.portfolio, inputs.joint_tax, plans, facts.account, as_of, revision)
    def refine(label):
        nonlocal payload
        # Native screening chooses the center; broker code only materializes it.
        if not add_lot_neighbors(inputs, plans, orders, proposals, payload, label, refine=True):
            return None
        payload = make_request(s.portfolio, inputs.joint_tax, plans, facts.account, as_of, revision)
        return payload, proposals, make_mandate(inputs, plans)
    result = score_candidates(payload, facts.plan_path, proposals, paths,
                              mandate=make_mandate(inputs, plans), refine=refine)
    decision = result['recommendation']
    if decision['authority'] != 'merrillfront-trade-recommend-v3' or decision['source_revision'] != revision:
        raise ValueError('Merrillfront recommendation does not match this broker snapshot')
    selected = decision['selected_candidate']
    label = selected['id']
    expected = next((c for c in payload['candidates'] if c['id'] == label), None)
    if expected is None or {**expected, 'cash_topup_usd': 0.0} != selected:
        raise ValueError('Merrillfront selected trades differ from executable broker orders')
    plan = replace(plans[label], source_revision=revision,
                   household_recommendation_id=decision['recommendation_id'],
                   planning_warnings=(inputs.joint_tax.provenance,))
    if name.startswith('merrillfront:'):
        result['allocation_id']=name.split(':',1)[1]
    result['tax_costs'] = plan.tax_scenarios
    from src.planner.plan_review import review_plan
    result['review'] = review_plan(plan, s.portfolio, orders[label])
    result['broker_review'] = dict(
        source_revision=revision,
        cash_after_usd=plan.post_trade_allocation.get('Cash', 0),
        sells=[dict(symbol=x.symbol, quantity=x.quantity, lot=x.lot_idx,
                    value_usd=x.market_value, gain_usd=x.pnl) for x in plan.sells],
        buys=[dict(symbol=x.symbol, quantity=float(x.shares), price_usd=float(x.price)) for x in orders[label]])
    state._publish_household_selection(s, name, target, state.OptResult(plan, orders[label], result))
    return jsonify(result)


@bp.post('/api/optimizer/joint-proposals')
def api_joint_proposals():
    """Prepare bounded exact baskets from saved Plan roots; no MC or selection."""
    from src.planner import joint_proposals, plan_allocation, joint_store
    from src.planner.merrillfront_trades import module

    command = request.get_json()
    if (not isinstance(command, dict) or set(command) not in (
            {'context_id', 'allocation_id'}, {'context_id', 'allocation_id', 'proposal_mode'})):
        raise ValueError('Joint preparation requires context, allocation IDs and an optional proposal mode')
    if state.CONFIG.default_allocation != 'merrillfront' or state.CONFIG.facts is None:
        raise ValueError('Joint preparation requires the shared Merrillfront Plan allocation')
    s = state._get_state()
    shared = module('allocation')
    plan = state.CONFIG.facts.plan_path
    snapshot = plan_allocation.snapshot(s.portfolio, state.CONFIG, state.MAPPING)
    mode = command.get('proposal_mode', 'selected')
    receipt = (shared.active_target(plan, snapshot) if mode == 'selected'
               else shared.proposal_target(plan, snapshot, mode=mode))
    if any(command[k] != receipt[k] for k in ('context_id', 'allocation_id')):
        raise ValueError('The displayed Plan allocation is stale; refresh before preparing trades')
    with state._optimizer_lock:
        inputs, reference, excluded = joint_proposals.allocation_inputs(
            receipt, lambda weights: state._optimizer_inputs(s, weights))
        plans, orders, envelope = joint_proposals.build(inputs, reference,
            account=state.CONFIG.facts.account, as_of=snapshot['as_of'],
            context_id=receipt['context_id'], book_sha256=snapshot['book_sha256'],
            **(dict(policy_search=receipt['policy_search']) if mode != 'selected' else {}))
        envelope['excluded_roots'] = excluded + envelope['excluded_roots']
        envelope.update(allocation_id=receipt['allocation_id'], selected=receipt['selected'],selection_id=receipt['selection_id'])
        if mode != 'selected':
            envelope['proposal_mode'] = mode
        # Re-read both the broker and saved personal-life selection. No self HTTP
        # call: native policy export is a separate coordinator operation.
        if state._state is not s or state._csv_mtimes() != s.csv_mtimes:
            raise ValueError('Broker inputs changed during joint preparation')
        current = plan_allocation.snapshot(s.portfolio, state.CONFIG, state.MAPPING)
        verified = (shared.active_target(plan, current) if mode == 'selected'
                    else shared.proposal_target(plan, current, mode=mode))
        if any(verified[key] != receipt[key] for key in ('allocation_id','selection_id')):
            raise ValueError('Plan or broker inputs changed during joint preparation')
        envelope['proposal_id'] = shared.digest(envelope)
        joint_store.retain(plan,envelope,plans,orders,inputs,s.csv_mtimes,joint_store.sources(state._input_files()))
        # Keep actual finalized objects for eventual receipt-bound publication.
        # This cache is not consulted by preview, order export or recommendation.
        _joint_preparation.clear()
        _joint_preparation[envelope['proposal_id']] = (s, plans, orders, envelope, inputs)
    return jsonify(envelope)


_joint_preparation: dict[str, tuple[state.PortfolioState, dict, dict, dict, dict]] = {}


@bp.post('/api/optimizer/joint-refine')
def api_joint_refine():
    """Materialize one native-selected neighborhood; no scoring or publication."""
    from src.planner import joint_proposals, plan_allocation, joint_store
    from src.planner.merrillfront_trades import module
    command = request.get_json()
    if (not isinstance(command, dict) or set(command) != {'proposal_id', 'source_id'}
            or any(not isinstance(v, str) or not v for v in command.values())):
        raise ValueError('Refinement requires the prepared proposal and native center IDs')
    current_state = state._get_state()
    if state.CONFIG.facts is None:
        raise ValueError('A shared household plan is required')
    plan_path=state.CONFIG.facts.plan_path
    shared = module('allocation')
    with state._optimizer_lock:
        saved = _joint_preparation.get(command['proposal_id'])
        if saved is None:
            artifact,plans,orders,_=joint_store.load(plan_path,command['proposal_id'],current_state.csv_mtimes)
            envelope=artifact['envelope']
            inputs={root:state._optimizer_inputs(current_state,{k:Decimal(str(v)) for k,v in family['target_weights'].items()})
                    for root,family in envelope['families'].items()}
            saved=(current_state,plans,orders,envelope,inputs)
        s, plans, orders, envelope, inputs = saved
        def current():
            if s is not current_state or state._state is not s or state._csv_mtimes() != s.csv_mtimes:
                raise ValueError('Broker inputs changed during joint refinement')
            snapshot = plan_allocation.snapshot(s.portfolio, state.CONFIG, state.MAPPING)
            mode = envelope.get('proposal_mode', 'selected')
            receipt = (shared.active_target(plan_path, snapshot) if mode == 'selected'
                       else shared.proposal_target(plan_path, snapshot, mode=mode))
            if any(receipt[k] != envelope[k] for k in ('context_id', 'allocation_id', 'selected','selection_id')):
                raise ValueError('Plan selection changed during joint refinement')
        current()
        refined = joint_proposals.refine(inputs, plans, orders, envelope, command['source_id'])
        current()
        if refined is None:
            return jsonify(added=False, proposal_id=envelope['proposal_id'])
        plans, orders, envelope = refined
        envelope['proposal_id'] = shared.digest(envelope)
        joint_store.retain(plan_path,envelope,plans,orders,inputs,s.csv_mtimes,
                           joint_store.sources(state._input_files()))
        _joint_preparation.clear()
        _joint_preparation[envelope['proposal_id']] = (s, plans, orders, envelope, inputs)
        return jsonify(added=True, proposals=envelope)


@bp.post('/api/optimizer/joint-review')
def api_joint_review():
    """Review retained exact orders against live inputs; no solve or publication."""
    from src.planner import joint_store, plan_allocation
    from src.planner.merrillfront_trades import module
    command=request.get_json()
    if not isinstance(command,dict) or set(command)!={'proposal_id','candidate_id','context_id','selection_id'}:
        raise ValueError('Joint review requires the proposal, basket and current selection identities')
    if state.CONFIG.default_allocation!='merrillfront' or state.CONFIG.facts is None:
        raise ValueError('Joint review requires the shared household Plan')
    s=state._get_state();plan=state.CONFIG.facts.plan_path;shared=module('allocation')
    with state._optimizer_lock:
        snapshot=plan_allocation.snapshot(s.portfolio,state.CONFIG,state.MAPPING)
        artifact,_,_,_=joint_store.load(plan,command['proposal_id'],s.csv_mtimes)
        envelope=artifact['envelope']
        mode=envelope.get('proposal_mode','selected')
        receipt=(shared.active_target(plan,snapshot) if mode=='selected'
                 else shared.proposal_target(plan,snapshot,mode=mode))
        if any(command[k]!=receipt[k] for k in ('context_id','selection_id')):
            raise ValueError('The selected household Plan changed before broker review')
        envelope=artifact['envelope'];root=envelope['arm_roots'].get(command['candidate_id'])
        choices={c['label']:c for c in receipt['acceptable_allocations']['candidates']}
        if (root not in choices or not choices[root]['feasible'] or choices[root]['policy']['status']!='complete'
                or choices[root]['target']['weights']!=envelope['families'][root]['target_weights']):
            raise ValueError('The retained basket lacks a complete current Plan allocation')
        inputs=state._optimizer_inputs(s,{k:Decimal(str(v)) for k,v in envelope['families'][root]['target_weights'].items()})
        _,_,review=joint_store.review(plan,command['proposal_id'],command['candidate_id'],inputs,snapshot,
                                    receipt['selection_id'],s.csv_mtimes)
        if (state._state is not s or state._csv_mtimes()!=s.csv_mtimes
                or shared.active_target(plan,plan_allocation.snapshot(s.portfolio,state.CONFIG,state.MAPPING))['selection_id']!=receipt['selection_id']):
            raise ValueError('Household or broker inputs changed during review')
        return jsonify(review)


@bp.route("/api/optimizer/household-recommendation")
def api_household_recommendation():
    """Read the same current native recommendation used by review and exports."""
    s = state._get_state()
    name, target, _ = _parse_target_args()
    if state.CONFIG.default_allocation=='merrillfront':
        from web.joint import current
        with state._optimizer_lock:
            selected=current(s,name,target)
        return jsonify(selected.household_result if selected is not None else dict(status='not_evaluated',recommendation=None))
    selected = state._household_selection.get(state._selection_key(s, name, target))
    if selected is None or selected.household_result is None:
        return jsonify(status='not_evaluated', recommendation=None)
    state._check_household_selection(selected)
    return jsonify(selected.household_result)


@bp.route("/api/optimizer/wealth-comparison")
@bp.route("/api/optimizer/edge-distribution")
def retired_account_comparison():
    return jsonify(error='Account-only scoring was retired. Use /api/optimizer/household-comparison for native household goals.'), 410


def _reviewed_opt():
    from src.planner.plan_review import review_plan
    s = state._get_state()
    name, target, simplification = _parse_target_args()
    if request.args.get('source') == 'household':
        # An explicit request from the optional Optimize publication view.
        with state._optimizer_lock:
            if state.CONFIG.default_allocation == 'merrillfront':
                from web.joint import current
                opt = current(s, name, target)
            else:
                opt = state._household_selection.get(state._selection_key(s, name, target))
                if opt is not None:
                    state._check_household_selection(opt)
            if opt is None:
                raise ValueError('This household study has no current publication')
    else:
        opt = state._get_opt(s, name, target, simplification)
    review = review_plan(opt.plan, s.portfolio, opt.buy_orders)
    return s, opt, review


@bp.route("/api/plan/review")
def api_plan_review():
    """Download the exact preview and lots, including blocked draft plans."""
    import json
    _, _, review = _reviewed_opt()
    if request.args.get('plan_id') != review['plan_id']:
        return jsonify(error='Plan changed. Refresh the preview before downloading.'), 409
    return Response(json.dumps(review, indent=2, default=str), mimetype='application/json',
                    headers={'Content-Disposition': f'attachment; filename=plan-{review["plan_id"]}.json'})


def _export_error(review):
    if request.args.get('plan_id') != review['plan_id']:
        return jsonify(error='Plan changed or no preview ID was supplied. Refresh and review the current plan.'), 409
    if review['export_blockers']:
        return jsonify(error='Order export requires resolved inputs.', reasons=review['export_blockers']), 422
    return None


@bp.route("/api/basket/sells")
def api_basket_sells():
    """A revision-bound bundle; Basket Trader itself cannot select lots."""
    import json
    import zipfile
    s, opt, review = _reviewed_opt()
    error = _export_error(review)
    if error is not None:
        return error
    sell_agg = _aggregate_sells_from_plan(opt.plan, s.portfolio)
    # Sell limits bound adverse execution; fills still require reconciliation.
    rows = [["SELL", agg.quantity, symbol, "STK", "SMART", "USD", "DAY", "LMT",
             str((Decimal(str(agg.market_value / agg.quantity)) * (1 - state.CONFIG.buy_limit_buffer)).quantize(Decimal('.01')))]
            for symbol, agg in sorted(sell_agg.items())]
    lots = io.StringIO()
    if review['specific_lots']:
        writer = csv.DictWriter(lots, fieldnames=list(review['specific_lots'][0]))
        writer.writeheader()
        writer.writerows(review['specific_lots'])
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, 'w') as bundle:
        bundle.writestr('orders.csv', _basket_csv(rows, 'orders.csv').get_data())
        bundle.writestr('specific-lots.csv', lots.getvalue())
        bundle.writestr('review.json', json.dumps(review, indent=2, default=str))
        bundle.writestr('READ-FIRST.txt', '\n'.join(review['review_instructions']))
    return Response(stream.getvalue(), mimetype='application/zip',
                    headers={'Content-Disposition': f'attachment; filename=sells-{review["plan_id"]}.zip'})


@bp.route("/api/basket/buys")
def api_basket_buys():
    """Buy orders must fit current USD cash, without hypothetical proceeds."""
    from src.planner.plan_review import available_usd
    s, opt, review = _reviewed_opt()
    error = _export_error(review)
    if error is not None:
        return error
    required = sum((o.limit_price * o.shares + max(state.CONFIG.min_commission,
                   state.CONFIG.commission_per_share * o.shares) for o in opt.buy_orders), Decimal(0))
    available = max(Decimal(0), available_usd(s.portfolio) - state.CONFIG.min_cash_reserve)
    if required > available:
        return jsonify(error='Buy limits and commissions exceed current USD cash. Reconcile sale fills or FX conversions and import fresh exports before generating a new buy plan.',
                       required_usd=float(required), available_usd=float(available)), 422
    rows = [["BUY", o.shares, o.symbol, "STK", "SMART", "USD", "DAY", "LMT", str(o.limit_price)] for o in opt.buy_orders]
    return _basket_csv(rows, f'basket-buys-{review["plan_id"]}.csv')
