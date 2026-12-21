"""Transport warning facts to shared Rust; no thresholds or exposure arithmetic."""
from copy import deepcopy


def context(bundle, *, evaluated_on, identity_basis):
    policy = bundle.get('policy', {})
    sources = []
    for symbol, snapshot in sorted(bundle.get('snapshots', {}).items()):
        fund = snapshot['fund']
        sources.append(dict(symbol=symbol, as_of=fund.get('as_of'),
            checked_on=bundle.get('checks', {}).get(symbol),
            max_holdings_age_days=policy.get('max_holdings_age_days', {}).get(snapshot['source']['provider']),
            max_checked_age_days=policy.get('max_checked_age_days'),
            source_id=snapshot['content_sha256'],
            zero_weight_rows=fund.get('coverage', {}).get('zero_weight_equity_rows', 0)))
    # The native assessor reads both of these fields from every request.
    return dict(evaluated_on=str(evaluated_on), sources=sources, identity_basis=identity_basis,
                analysis_only=False, assumptions=[])


def assess(facts, *, binary, projection=None, review=None, findings=(), expected_engine=None):
    from tools.trades.composition import _invoke
    request = dict(deepcopy(facts), projection=projection, review=review, findings=list(findings))
    result, engine = _invoke(request, binary, 'rebalance_warnings')
    if expected_engine is not None and engine != expected_engine:
        raise ValueError('Native engine changed during warning assessment')
    return result
