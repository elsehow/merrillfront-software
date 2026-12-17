from dataclasses import replace
from datetime import date
from decimal import Decimal as D
import json
from types import SimpleNamespace

import pytest

from src.planner import joint_store as store, household_scoring, household_search
from src.planner.config import SymbolMapping
from src.planner.optimizer.composition import _digest, _source
from src.planner.optimizer.trade_plan import BuyAction
from src.planner.optimizer.types import BuyOrder
from src.planner.optimizer.verify import _request_id, build_request
from src.planner.orders import finalize_buy_orders
from tests.planner.test_plan_review import fixture
from tests.planner.test_household_scoring import fixture as tax_fixture
from tests.planner.test_optimizer import _config


def prepared(tmp_path,monkeypatch):
    plan,book=fixture();_,model=tax_fixture()
    book=replace(book,cash=replace(book.cash,balances=(('USD',D(3500)),('CAD',D(2250)))))
    plan=replace(plan,household_recommendation_id='',post_trade_allocation={'US':9000.,'Bonds':2000.,'Cash':3999.},
        sells=(replace(plan.sells[0], action='rebal_sell', lot_id=book.lots[0].lot_id),),
        buys=(BuyAction('VGSH','Bonds',2000.,(('Bonds',D(1)),),quantity=40),),
        tax_scenarios={'provenance':'fixture','precise':D('1.01234567890123456789')})
    orders=[BuyOrder('VGSH','Bonds',40,D(50),D('50.10'),D(2004),date.today().isoformat())]
    config = _config(min_cash_reserve=D(2000), buy_limit_buffer=D('.002'), min_commission=D('.5'),
                     commission_per_share=D(0), estimated_spread_pct=D(0))
    mapping = SymbolMapping({'VTI': {'US': D(1)}, 'VGSH': {'Bonds': D(1)}}, {}, True)
    inputs=SimpleNamespace(portfolio=book,joint_tax=model,config=config,mapping=mapping,
                           target_allocation={'US':D('.6'),'Bonds':D('.13333333333333333')})
    plan = finalize_buy_orders(plan, book, orders, config, mapping, inputs.target_allocation,
                               frozen_marks={'VGSH': D(50)})
    shared=store.module('allocation');monkeypatch.setattr(shared,'root',lambda _:tmp_path)
    opening=household_scoring.make_request(book,model,{'baseline':plan},'broker',date.today().isoformat(),'a'*64,
                                           orders_by_plan={'baseline':orders})
    envelope=dict(schema_version=1,kind='joint_broker_proposals',context_id='a'*64,selection_id='selected',
        broker_book_sha256='book',opening_request=opening,arm_roots={'baseline':'60'},
        families={'60':dict(target_weights={k:float(v) for k,v in inputs.target_allocation.items()},
                           mandate=dict(blocked_buy_symbols=[],restricted_loss_lots=[]))})
    envelope['proposal_id']=shared.digest(envelope)
    source=tmp_path/'broker.py';source.write_text('fixture source')
    revision=['today','inputs'];files=store.sources([source])
    def forbidden(*a,**k): raise AssertionError('Retained baskets must never be solved again')
    monkeypatch.setattr(household_search,'build_candidates',forbidden)
    artifact=store.retain('plan',envelope,{'baseline':plan},{'baseline':orders},{'60':inputs},revision,files)
    return envelope,plan,orders,inputs,revision,artifact,source


def test_retained_objects_roundtrip_and_review_without_solver_or_authority(tmp_path,monkeypatch):
    envelope,plan,orders,inputs,revision,artifact,_=prepared(tmp_path,monkeypatch)
    saved,plans,restored,identity=store.load('plan',envelope['proposal_id'],revision)
    assert plans=={'baseline':plan} and restored=={'baseline':orders}
    assert restored['baseline'][0].limit_price.as_tuple()==orders[0].limit_price.as_tuple()
    assert identity==artifact and saved['envelope']==envelope
    reviewed,buys,receipt=store.review('plan',envelope['proposal_id'],'baseline',inputs,
        dict(book_sha256='book',as_of=date.today().isoformat()),'selected',revision)
    assert reviewed.sells==plan.sells and buys==orders
    assert reviewed.household_recommendation_id==''
    assert receipt['candidate']==envelope['opening_request']['candidates'][0]
    assert receipt['execution_authority'] is False
    assert not any('Optimize' in b for b in receipt['review']['export_blockers'])
    assert receipt['review']['specific_lots'][0]['broker_lot_id']=='broker-123'


def test_stale_sources_revision_selection_and_book_reject(tmp_path,monkeypatch):
    env,_,_,inputs,rev,_,source=prepared(tmp_path,monkeypatch)
    with pytest.raises(ValueError,match='inputs or retained'):
        store.load('plan',env['proposal_id'],['today','changed'])
    for book,selection in [('other','selected'),('book','other')]:
        with pytest.raises(ValueError,match='snapshot, selection'):
            store.review('plan',env['proposal_id'],'baseline',inputs,dict(book_sha256=book),selection,rev)
    source.write_text('new execution rules')
    with pytest.raises(ValueError,match='inputs or retained'):store.load('plan',env['proposal_id'],rev)


def test_changed_quantities_prices_limits_and_tax_facts_cannot_be_substituted(tmp_path,monkeypatch):
    env,plan,orders,inputs,rev,_,source=prepared(tmp_path,monkeypatch)
    for order in [replace(orders[0],shares=41),replace(orders[0],price=D(51)),
                  replace(orders[0],limit_price=D('50.11')),replace(orders[0],shares=True),
                  replace(orders[0],limit_price=D(200),dollars=D(8000))]:
        with pytest.raises(ValueError):
            store.retain('plan',env,{'baseline':plan},{'baseline':[order]},{'60':inputs},rev,store.sources([source]))
    inputs.joint_tax=replace(inputs.joint_tax,ca_gain_per_lot={0:1})
    with pytest.raises(ValueError,match='tax facts'):
        store.review('plan',env['proposal_id'],'baseline',inputs,
            dict(book_sha256='book',as_of=date.today().isoformat()),'selected',rev)


def test_corrupt_file_and_path_traversal_cannot_restore(tmp_path,monkeypatch):
    env,_,_,_,rev,artifact,_=prepared(tmp_path,monkeypatch)
    with pytest.raises(ValueError,match='identity'):store.load('plan','../other',rev)
    from pathlib import Path
    path=Path(artifact['path']);value=json.loads(path.read_text())
    value['orders']['baseline'][0]['shares']=41;path.write_text(json.dumps(value))
    with pytest.raises(ValueError,match='inputs or retained'):store.load('plan',env['proposal_id'],rev)


def test_rehashed_artifact_cannot_replace_the_proposal_envelope(tmp_path, monkeypatch):
    env, _, _, _, revision, artifact, _ = prepared(tmp_path, monkeypatch)
    from pathlib import Path
    original = Path(artifact['path'])
    changed = json.loads(original.read_text())
    changed['envelope']['opening_request']['candidates'][0]['buys'][0]['value_usd'] = 1
    identity = store.module('allocation').digest(changed)
    (original.parent / (identity + '.json')).write_text(json.dumps(changed))
    (original.parent / (env['proposal_id'] + '.index.json')).write_text(json.dumps({'artifact': identity}))
    with pytest.raises(ValueError, match='inputs or retained'):
        store.load('plan', env['proposal_id'], revision)


def test_one_proposal_cannot_replace_its_retained_objects(tmp_path,monkeypatch):
    env,plan,orders,inputs,rev,artifact,source=prepared(tmp_path,monkeypatch)
    changed=replace(plan,verification='a different execution review')
    with pytest.raises(ValueError,match='cannot replace'):
        store.retain('plan',env,{'baseline':changed},{'baseline':orders},{'60':inputs},rev,store.sources([source]))
    assert store.load('plan',env['proposal_id'],rev)[1]['baseline']==plan
    assert store.load('plan',env['proposal_id'],rev)[3]==artifact


def test_retained_order_limits_must_be_funded_in_usd(tmp_path, monkeypatch):
    _, plan, orders, inputs, _, _, _ = prepared(tmp_path, monkeypatch)
    # At marks the book can fund the buy and reserve exactly, but the
    # additional $4 limit-price buffer cannot be funded by the CAD balance.
    book = replace(inputs.portfolio, cash=replace(inputs.portfolio.cash,
        balances=(('USD', D(3001)), ('CAD', D(2998)))))
    inputs.portfolio = book
    mandate = dict(blocked_buy_symbols=[], restricted_loss_lots=[])
    with pytest.raises(ValueError, match='stale or invalid'):
        store.validate_orders(plan, orders, inputs, mandate)

    # Even recalculating the public bindings cannot turn the old receipt into
    # evidence that this changed source book can fund the same executable orders.
    receipt = {k: v for k, v in plan.verification_receipt.items() if k != 'receipt_sha256'}
    request = build_request(plan, book, inputs.config, inputs.mapping, orders=orders,
                            frozen_marks=plan.verification_context['frozen_marks'])
    receipt.update(source_sha256=_source(book), request_sha256=_request_id(request))
    with pytest.raises(ValueError, match='breach available USD cash or reserve'):
        store.validate_orders(replace(plan, verification_receipt={**receipt, 'receipt_sha256': _digest(receipt)}),
                              orders, inputs, mandate)


def test_retained_replay_rejects_changed_cost_policy_or_forged_receipt(tmp_path, monkeypatch):
    _, plan, orders, inputs, _, _, _ = prepared(tmp_path, monkeypatch)
    mandate = dict(blocked_buy_symbols=[], restricted_loss_lots=[])
    with pytest.raises(ValueError, match='requires a rounded verification receipt'):
        store.validate_orders(replace(plan, verification_receipt={}), orders, inputs, mandate)

    forged = {k: v for k, v in plan.verification_receipt.items() if k != 'receipt_sha256'}
    forged['purchases'] = [{**forged['purchases'][0], 'commission_usd': '999.00'}]
    with pytest.raises(ValueError, match='differs from current native rounded verification'):
        store.validate_orders(replace(plan, verification_receipt={**forged, 'receipt_sha256': _digest(forged)}),
                              orders, inputs, mandate)

    inputs.config = replace(inputs.config, estimated_spread_pct=D('.01'))
    with pytest.raises(ValueError, match='Current inputs differ'):
        store.validate_orders(plan, orders, inputs, mandate)


def test_installed_planner_and_new_modules_are_bound(tmp_path, monkeypatch):
    package = tmp_path / 'installed' / 'planner'
    package.mkdir(parents=True)
    module = package / 'joint_store.py'
    module.write_text('# invented installed planner')
    monkeypatch.setattr(store, '__file__', str(module))
    env, _, _, _, revision, _, _ = prepared(tmp_path, monkeypatch)
    saved, *_ = store.load('plan', env['proposal_id'], revision)
    assert saved['source_files'][str(module.resolve())] == store.sha(module)

    # Every old path still has the expected hash. The active package changed.
    (package / 'orders.py').write_text('# newly installed module')
    with pytest.raises(ValueError, match='inputs or retained'):
        store.load('plan', env['proposal_id'], revision)
