"""Broker transport only; proposal construction stays in ibkr-transition.

The offline adapter invokes the same read/proposal handlers without a listener.
Its allowlist excludes order export, refresh and execution endpoints.
"""
import json
import subprocess
from urllib.request import Request, build_opener, ProxyHandler, HTTPRedirectHandler

from tools import runtime


ROUTES = {
    '/api/optimizer/allocation-snapshot': 'GET',
    '/api/optimizer/joint-proposals': 'POST',
    '/api/optimizer/joint-refine': 'POST',
    '/api/optimizer/joint-review': 'POST',
}


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise ValueError('Broker redirects are forbidden')


def request(path, command=None, *, timeout=1800):
    method = 'GET' if command is None else 'POST'
    if ROUTES.get(path) != method:
        raise ValueError('Unsupported broker operation')
    if runtime.mode() == 'demo':
        root = runtime.required_path('IBKR_TRANSITION_APP_ROOT')
        python = runtime.executable('IBKR_TRANSITION_PYTHON')
        adapter = root/'tools/offline_broker.py'
        if not adapter.is_file():
            raise ValueError('Installed offline broker adapter is missing')
        result = subprocess.run([str(python), str(adapter)],
            input=json.dumps(dict(path=path, command=command)),
            text=True, capture_output=True, timeout=timeout, cwd=root)
        if result.returncode:
            raise ValueError('Offline broker failed: '+result.stderr[-1200:])
        return json.loads(result.stdout)
    body = None if command is None else json.dumps(command).encode()
    req = Request(runtime.broker_url(path), data=body,
                  headers={'Content-Type': 'application/json'}, method=method)
    with build_opener(ProxyHandler({}), NoRedirect()).open(req, timeout=timeout) as response:
        return json.load(response)
