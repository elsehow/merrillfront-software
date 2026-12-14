"""Review receipts retain identity, exact decimal transport and blocked drafts."""
from src.planner.service import commands
from tests.planner.test_plan_review import fixture
from src.planner.plan_review import review_plan


def test_review_requires_current_identity_and_retains_blocked_draft(monkeypatch):
    plan, book = fixture()
    review = review_plan(plan, book, [])
    review['export_blockers'] = ['Missing invented basis']
    monkeypatch.setattr(commands, '_reviewed_opt', lambda query: (None, None, review))
    stale = commands.dispatch('/api/plan/review', query={'plan_id':'old'})
    assert stale.status == 409
    result = commands.dispatch('/api/plan/review', query={'plan_id':review['plan_id']})
    assert result.status == 200
    assert result.body['export_blockers'] == ['Missing invented basis']
    assert result.body['specific_lots'] == review['specific_lots']
    assert result.headers['Content-Disposition'] == f'attachment; filename=plan-{review["plan_id"]}.json'
