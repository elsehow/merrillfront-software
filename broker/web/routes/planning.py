"""Explicit private spending proxy; native planning belongs to Merrillfront."""
from __future__ import annotations

import json
import os
from urllib.parse import urlsplit
import threading
from urllib.error import URLError
from urllib.request import Request, urlopen

from flask import Blueprint, jsonify, request

from src.planner.runtime import mode

bp = Blueprint('planning', __name__, url_prefix='/api/planning')
_MAPPING_LOCK = threading.Lock()


def upstream(path, body=None):
    if mode() != 'private':
        raise ValueError('Live spending transport is disabled in demo mode')
    base = os.environ.get('MERRILLFRONT_API_URL', '')
    url = urlsplit(base)
    if (url.scheme != 'http' or url.hostname not in ('127.0.0.1', '::1')
            or not url.port or url.username or url.password
            or url.path not in ('', '/') or url.query or url.fragment):
        raise ValueError('Configure MERRILLFRONT_API_URL as an explicit loopback HTTP endpoint')
    if path not in ('spending', 'plan-view', 'lm-mapping'):
        raise ValueError('Unsupported spending proxy route')
    data = None if body is None else json.dumps(body, allow_nan=False).encode()
    req = Request(base.rstrip('/') + '/api/' + path, data=data,
                  headers={'Content-Type': 'application/json'},
                  method='GET' if body is None else 'PUT')
    with urlopen(req, timeout=60) as response:
        raw = response.read()
        return json.loads(raw) if raw else {'ok': True}


@bp.errorhandler(URLError)
@bp.errorhandler(TimeoutError)
def unavailable(error):
    return jsonify(error='Merrillfront spending service is unavailable. Try refreshing.'), 503


@bp.get('/spending')
def spending():
    result = upstream('spending')
    if not isinstance(result, dict) or not isinstance(result.get('categories'), list):
        return jsonify(error='Merrillfront returned an invalid spending response.'), 502
    return jsonify(result)


@bp.get('/goals')
def goals():
    plan = upstream('plan-view')
    return jsonify(ladder=plan['ladder'], essentials=plan['essentials'])


@bp.get('/mapping')
def mapping():
    return jsonify(upstream('lm-mapping'))


def valid_mapping(value):
    if not isinstance(value, dict) or len(value) > 500:
        return False
    def assignment(a):
        return (a is None or a in ('essential', 'unmodeled') if not isinstance(a, dict) else
                len(a) == 1 and next(iter(a)) in ('goal', 'income') and
                isinstance(next(iter(a.values())), str) and len(next(iter(a.values()))) <= 200)
    return all(isinstance(k, str) and len(k) <= 300 and assignment(v) for k, v in value.items())


@bp.put('/mapping')
def save_mapping():
    body = request.get_json(silent=True)
    if not isinstance(body, dict) or set(body) != {'base', 'mapping'} or not all(valid_mapping(body[k]) for k in body):
        return jsonify(error='Invalid category mapping.'), 400
    with _MAPPING_LOCK:
        if upstream('lm-mapping') != body['base']:
            return jsonify(error='Mappings changed in Merrillfront. Refresh before editing.'), 409
        upstream('lm-mapping', body['mapping'])
    return jsonify(body['mapping'])


@bp.post('/preview')
def preview():
    return jsonify(error='This preview is retired. Use Merrillfront Plan and Check.'), 410
