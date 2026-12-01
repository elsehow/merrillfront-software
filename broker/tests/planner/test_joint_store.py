from dataclasses import replace
from datetime import date
from decimal import Decimal as D
import json
from types import SimpleNamespace

import pytest

from src.planner import joint_store as store, household_scoring, household_search
from src.planner.optimizer.trade_plan import BuyAction
from src.planner.optimizer.types import BuyOrder
from tests.planner.test_plan_review import fixture
from tests.planner.test_household_scoring import fixture as tax_fixture


def prepared(tmp_path,monkeypatch):
    plan,book=fixture();_,model=tax_fixture()
    book=replace(book,cash=replace(book.cash,balances=(('USD',D(3500)),('CAD',D(2250)))))
    plan=replace(plan,household_recommendation_id='',post_trade_allocation={'US':9000.,'Bonds':2000.,'Cash':3999.},
        buys=(BuyAction('VGSH','Bonds',2000.,(('Bonds',D(1)),),quantity=40),),
        tax_scenarios={'provenance':'fixture','precise':D('1.01234567890123456789')})
    orders=[BuyOrder('VGSH','Bonds',40,D(50),D('50.10'),D(2004),date.today().isoformat())]
    inputs=SimpleNamespace(portfolio=book,joint_tax=model,config=SimpleNamespace(min_cash_reserve=D(2000)),
                           target_allocation={'US':D('.6'),'Bonds':D('.13333333333333333')})
    shared=store.module('allocation');monkeypatch.setattr(shared,'root',lambda _:tmp_path)
    opening=household_scoring.make_request(book,model,{'baseline':plan},'broker',date.today().isoformat(),'a'*64)
    envelope=dict(schema_version=1,kind='joint_broker_proposals',context_id='a'*64,selection_id='selected',
        broker_book_sha256='book',opening_request=opening,arm_roots={'baseline':'60'},
        families={'60':dict(target_weights={k:float(v) for k,v in inputs.target_allocation.items()},
                           mandate=dict(blocked_buy_symbols=[],restricted_loss_lots=[]))})
    envelope['proposal_id']=shared.digest(envelope)
    source=tmp_path/'broker.py';source.write_text('fixture source')
    revision=['today','inputs'];files={str(source):store.sha(source)}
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
            store.retain('plan',env,{'baseline':plan},{'baseline':[order]},{'60':inputs},rev,{str(source):store.sha(source)})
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


def test_one_proposal_cannot_replace_its_retained_objects(tmp_path,monkeypatch):
    env,plan,orders,inputs,rev,artifact,source=prepared(tmp_path,monkeypatch)
    changed=replace(plan,verification='a different execution review')
    with pytest.raises(ValueError,match='cannot replace'):
        store.retain('plan',env,{'baseline':changed},{'baseline':orders},{'60':inputs},rev,{str(source):store.sha(source)})
    assert store.load('plan',env['proposal_id'],rev)[1]['baseline']==plan
    assert store.load('plan',env['proposal_id'],rev)[3]==artifact


def test_retained_order_limits_must_be_funded_in_usd(tmp_path, monkeypatch):
    _, plan, orders, inputs, _, _, _ = prepared(tmp_path, monkeypatch)
    # At marks the book can fund the buy and reserve exactly, but the
    # additional $4 limit-price buffer cannot be funded by the CAD balance.
    book = replace(inputs.portfolio, cash=replace(inputs.portfolio.cash,
        balances=(('USD', D(3001)), ('CAD', D(2998)))))
    with pytest.raises(ValueError, match='Order limits breach'):
        store.validate_orders(plan, orders, book, inputs.config,
                              dict(blocked_buy_symbols=[], restricted_loss_lots=[]))
