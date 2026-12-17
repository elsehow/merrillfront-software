"""Invoke the selected native study tools with a JSON input."""
import json
import os
import subprocess

from tools import runtime


def request(action, payload, *, binary=None):
    command = [str(binary or runtime.binary('finplan')), 'study-tools', *action]
    env = {key: os.environ[key] for key in ('PATH', 'HOME', 'TMPDIR', 'LANG', 'LC_ALL', 'LD_LIBRARY_PATH')
           if key in os.environ}
    result = subprocess.run(command, input=json.dumps(payload, allow_nan=False),
                            capture_output=True, text=True, env=env)
    if result.returncode:
        raise ValueError(result.stderr.strip() or 'Native study command failed')
    return json.loads(result.stdout)
