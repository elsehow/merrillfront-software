from datetime import date
import io
import json
import zipfile
from dataclasses import replace
from decimal import Decimal as D
from types import SimpleNamespace

from web import create_app, state
from web.routes import portfolio as routes
from src.planner.optimizer.types import BuyOrder
from src.planner.plan_review import review_plan
from tests.planner.test_plan_review import fixture as review_fixture
from tests.planner.test_optimizer import _config


def setup_review(monkeypatch, orders=()):
    plan, book = review_fixture()
    plan = replace(plan, household_recommendation_id='')
    review = review_plan(plan, book, list(orders))
    monkeypatch.setattr(routes, '_reviewed_opt', lambda: (
        SimpleNamespace(portfolio=book), SimpleNamespace(plan=plan, buy_orders=list(orders)), review))
    monkeypatch.setattr(state, 'CONFIG', replace(_config(), min_cash_reserve=D(0)))
    return create_app().test_client(), review


def test_stale_preview_is_refused_for_both_order_stages(monkeypatch):
    client, _ = setup_review(monkeypatch)
    assert client.get('/api/basket/sells?plan_id=old').status_code == 409
    assert client.get('/api/basket/buys?plan_id=old').status_code == 409


def test_sell_bundle_preserves_exact_lots_and_review(monkeypatch):
    client, review = setup_review(monkeypatch)
    response = client.get('/api/basket/sells?plan_id=' + review['plan_id'])
    assert response.status_code == 200
    with zipfile.ZipFile(io.BytesIO(response.data)) as bundle:
        assert b'broker-123' in bundle.read('specific-lots.csv')
        assert b'LMT' in bundle.read('orders.csv')
        assert b'MKT' not in bundle.read('orders.csv')
        assert json.loads(bundle.read('review.json'))['plan_id'] == review['plan_id']


def test_buys_cannot_spend_pending_sales_or_foreign_cash(monkeypatch):
    order = BuyOrder('VTI', 'US', 20, D(100), D(103), D(2060), quote_as_of=date.today().isoformat())
    client, review = setup_review(monkeypatch, [order])
    response = client.get('/api/basket/buys?plan_id=' + review['plan_id'])
    assert response.status_code == 422
    assert response.json['available_usd'] == 1000


def test_blocked_plan_review_is_downloadable_but_orders_are_not(monkeypatch):
    client, review = setup_review(monkeypatch)
    review['export_blockers'] = ['Missing Canadian basis']
    suffix = '?plan_id=' + review['plan_id']
    assert client.get('/api/plan/review' + suffix).status_code == 200
    assert client.get('/api/basket/sells' + suffix).status_code == 422
