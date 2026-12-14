"""One offline request to planning services; never opens a listener."""
import contextlib
import argparse
from datetime import date
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.planner.runtime import mode

ROUTES = {
    '/api/optimizer/allocation-snapshot': 'GET',
    '/api/optimizer/joint-proposals': 'POST',
    '/api/optimizer/joint-refine': 'POST',
    '/api/optimizer/joint-review': 'POST',
    '/api/optimizer/household-recommendation': 'GET',
    '/api/plan/review': 'GET',
}


def validate(command):
    if mode() != 'demo':
        raise ValueError('Offline broker requires explicit demo mode')
    if os.environ.get('MERRILLFRONT_ENV_FILE') or os.environ.get('MERRILLFRONT_BROKER_URL'):
        raise ValueError('Demo cannot receive a credentials file or live broker URL')
    if (not isinstance(command, dict) or not {'path', 'command'} <= set(command) <= {'path', 'command', 'query'}
            or not isinstance(command['path'], str) or command['path'] not in ROUTES
            or (command['command'] is None) != (ROUTES[command['path']] == 'GET')
            or (command['command'] is not None and not isinstance(command['command'], dict))):
        raise ValueError('Offline broker operation is not allowed')
    query = command.get('query', {})
    if (not isinstance(query, dict) or set(query)-{'target','plan_id','allocation_id','source'}
            or ('source' in query and (command['path'] != '/api/plan/review' or query['source'] != 'household'))
            or any(not isinstance(v,str) for v in query.values())
            or (query and ROUTES[command['path']] != 'GET')):
        raise ValueError('Offline broker query is not allowed')


def deny_network(event, args):
    # Defense in depth for Python libraries; deployment also denies worker
    # egress. Native extensions need the OS boundary, not this audit hook alone.
    if event in ('socket.connect', 'socket.bind', 'socket.getaddrinfo'):
        raise PermissionError('Offline broker has no network authority')


def pretrade_review(command, review, accounting):
    """Inspect the exact retained basket already checked by joint-review."""
    if mode() != 'demo' or command['path'] != '/api/optimizer/joint-review':
        raise ValueError('Native pretrade requires an explicit offline joint review')
    from src.planner.service import state
    from src.planner import joint_store, pretrade
    if state.CONFIG.facts is None:
        raise ValueError('Native pretrade requires a successful retained joint review')
    plan = state.CONFIG.facts.plan_path
    current = state._get_state()
    artifact, _, _, identity = joint_store.load(plan, command['command']['proposal_id'], current.csv_mtimes)
    envelope = artifact['envelope']
    if (review.get('artifact') != identity or review.get('context_id') != envelope['context_id']
            or review.get('selection_id') != envelope['selection_id']
            or review.get('candidate') not in envelope['opening_request']['candidates']):
        raise ValueError('Pretrade basket differs from the retained broker review')
    request = {**envelope['opening_request'], 'candidates': [review['candidate']]}
    result = pretrade.assess(request, plan, accounting)
    _, _, _, after = joint_store.load(plan, command['command']['proposal_id'], current.csv_mtimes)
    if state._get_state() is not current or state._csv_mtimes() != current.csv_mtimes or after != identity:
        raise ValueError('Broker inputs changed during offline pretrade review')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--http-response', action='store_true')
    parser.add_argument('--pretrade-accounting', type=Path,
                        help='Attach a native dry run to joint-review using this explicit accounting evidence')
    args = parser.parse_args()
    command = json.load(sys.stdin)
    validate(command)
    if args.pretrade_accounting is not None and command['path'] != '/api/optimizer/joint-review':
        raise ValueError('--pretrade-accounting requires joint-review')
    sys.addaudithook(deny_network)
    from src.planner import offline, clock
    with contextlib.redirect_stdout(sys.stderr):
        with clock.freeze(date.fromisoformat(offline.observations()['as_of'])):
            from src.planner.service.commands import dispatch
            response = dispatch(command['path'], command['command'], command.get('query', {}))
        result = response.body
        if not isinstance(result, dict):
            raise ValueError(f'Offline broker response {response.status}: {result}')
        if args.pretrade_accounting is not None:
            if response.status != 200:
                raise ValueError('Native pretrade requires a successful broker review')
            with clock.freeze(date.fromisoformat(offline.observations()['as_of'])):
                result['native_pretrade'] = pretrade_review(command, result, args.pretrade_accounting)
        if args.http_response:
            result = dict(status=response.status, body=result,
                          headers={k:response.headers[k] for k in ('Content-Type','Content-Disposition')
                                   if k in response.headers})
        elif response.status != 200:
            raise ValueError(f'Offline broker response {response.status}: {result}')
    print(json.dumps(result, allow_nan=False))
    body = result['body'] if args.http_response else result
    if args.pretrade_accounting is not None and not body['native_pretrade']['all_execution_feasible']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
