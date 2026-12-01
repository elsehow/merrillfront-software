"""Refuse a second reader of MERRILLFRONT_MODE.

Twenty-three places used to read the variable with three different meanings
for an unset or misspelled value. Each runtime now has one reader that
validates it; everything else asks that reader.
"""
import ast
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
VARIABLE = 'MERRILLFRONT_MODE'
READERS = {
    'shared/tools/runtime.py': 'mode() or stated_mode() from tools.runtime',
    'broker/src/planner/runtime.py': 'mode() or stated_mode() from src.planner.runtime',
    'shared/crates/domain/src/runtime_mode.rs': 'domain::RuntimeMode::current()',
}
# Compares the mode written in a runtime configuration file with a release
# manifest; it never asks which mode this process runs in.
CONFIGURATION_CHECKS = {'shared/tools/migration/release.py'}
PYTHON = ('shared/tools', 'broker/src', 'broker/web', 'broker/tools', 'broker/wsgi.py')
RUST = ('shared/crates',)
RUST_READ = re.compile(r'\bvar(_os)?\(\s*"' + VARIABLE + r'"\s*\)')
SKIPPED = {'.venv', 'node_modules', 'target', 'tests'}


def python_reads(source):
    lines = []
    for node in ast.walk(ast.parse(source)):
        if (isinstance(node, ast.Call) and node.args and isinstance(node.args[0], ast.Constant)
                and node.args[0].value == VARIABLE and isinstance(node.func, ast.Attribute)
                and node.func.attr in ('get', 'getenv', 'pop')):
            lines.append(node.lineno)
        elif (isinstance(node, ast.Subscript) and isinstance(node.ctx, ast.Load)
              and isinstance(node.slice, ast.Constant) and node.slice.value == VARIABLE):
            lines.append(node.lineno)
    return sorted(lines)


def rust_reads(source):
    return [number for number, line in enumerate(source.splitlines(), 1) if RUST_READ.search(line)]


def _files(root, locations, suffix):
    for location in locations:
        start = root / location
        for path in ([start] if start.is_file() else sorted(start.rglob('*' + suffix))):
            name = path.relative_to(root).as_posix()
            if (not SKIPPED & set(path.parts) and not path.name.startswith('test_')
                    and name not in READERS and name not in CONFIGURATION_CHECKS):
                yield name, path.read_text()


def violations(root):
    found = []
    for locations, suffix, reads, fix in (
            (PYTHON, '.py', python_reads, 'call mode() or stated_mode() from this package\'s runtime module'),
            (RUST, '.rs', rust_reads, 'call domain::RuntimeMode::current()')):
        found += [f'{name}:{line}: reads {VARIABLE} directly; {fix}, which validates the value'
                  for name, source in _files(root, locations, suffix) for line in reads(source)]
    return found


if __name__ == '__main__':
    problems = violations(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT)
    print('\n'.join(problems), file=sys.stderr)
    sys.exit(1 if problems else 0)
