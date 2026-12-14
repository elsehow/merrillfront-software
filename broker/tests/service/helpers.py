"""Convenient protocol calls for framework-free service tests."""
from types import SimpleNamespace
from urllib.parse import urlsplit, parse_qsl
from src.planner.service.commands import dispatch


class Client:
    def call(self, path, command=None):
        uri = urlsplit(path)
        result = dispatch(uri.path, command, dict(parse_qsl(uri.query)))
        return SimpleNamespace(status_code=result.status, json=result.body, headers=result.headers)

    def get(self, path):
        return self.call(path)

    def post(self, path, json):
        return self.call(path, json)
