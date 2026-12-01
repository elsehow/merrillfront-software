"""Explicit private broker worker; startup does not refresh quotes or run studies."""
import os
from urllib.parse import urlsplit
from web import app
from src.planner.runtime import mode


def endpoint():
    if mode() != 'private':
        raise ValueError('The live broker worker is unavailable in demo mode')
    value = os.environ.get('MERRILLFRONT_BROKER_URL')
    if not value:
        raise ValueError('Configure MERRILLFRONT_BROKER_URL explicitly')
    url = urlsplit(value)
    if (url.scheme != 'http' or url.hostname not in ('127.0.0.1','::1')
            or not url.port or url.username or url.password or url.query
            or url.fragment or url.path not in ('','/')):
        raise ValueError('Broker worker requires an explicit numeric loopback HTTP endpoint')
    return url.hostname, url.port


if __name__ == '__main__':
    host, port = endpoint()
    app.run(host=host, port=port, debug=False, use_reloader=False, threaded=True)
