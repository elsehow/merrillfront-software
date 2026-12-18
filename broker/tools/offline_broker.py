"""One offline request to the allocation snapshot; never opens a listener."""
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
}


def validate(command):
    if mode() != 'demo':
        raise ValueError('Offline broker requires explicit demo mode')
    if os.environ.get('MERRILLFRONT_ENV_FILE') or os.environ.get('MERRILLFRONT_BROKER_URL'):
        raise ValueError('Demo cannot receive a credentials file or live broker URL')
    if (not isinstance(command, dict) or set(command) != {'path', 'command'}
            or not isinstance(command['path'], str) or command['path'] not in ROUTES
            or (command['command'] is None) != (ROUTES[command['path']] == 'GET')):
        raise ValueError('Offline broker operation is not allowed')


def deny_network(event, args):
    # Defense in depth for Python libraries; deployment also denies worker
    # egress. Native extensions need the OS boundary, not this audit hook alone.
    if event in ('socket.connect', 'socket.bind', 'socket.getaddrinfo'):
        raise PermissionError('Offline broker has no network authority')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--http-response', action='store_true')
    args = parser.parse_args()
    command = json.load(sys.stdin)
    validate(command)
    sys.addaudithook(deny_network)
    from src.planner import offline, clock
    with contextlib.redirect_stdout(sys.stderr):
        with clock.freeze(date.fromisoformat(offline.observations()['as_of'])):
            from src.planner.service.commands import dispatch
            response = dispatch(command['path'], command['command'])
        result = response.body
        if not isinstance(result, dict):
            raise ValueError(f'Offline broker response {response.status}: {result}')
        if args.http_response:
            result = dict(status=response.status, body=result,
                          headers={k:response.headers[k] for k in ('Content-Type','Content-Disposition')
                                   if k in response.headers})
        elif response.status != 200:
            raise ValueError(f'Offline broker response {response.status}: {result}')
    print(json.dumps(result, allow_nan=False))


if __name__ == '__main__':
    main()
