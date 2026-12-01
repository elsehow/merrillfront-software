"""Refuse a default for the company target basis or the identity basis.

Readiness, projection and the optimizer each used to fill in a different basis
when a caller left one out, so one portfolio was read three ways. A basis is
now stated by whoever asks for the calculation.
"""
import ast
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ('shared/tools', 'broker/src', 'broker/web', 'broker/tools', 'broker/tests')
BASES = {'target_basis', 'identity_basis'}
OPTIONS = {'--target-basis', '--identity-basis'}
FIX = ('remove the default and have the caller state it; the allowed values are '
       'TARGET_BASES and IDENTITY_BASES in shared/tools/trades/composition.py')


def _constant(node):
    return node.value if isinstance(node, ast.Constant) else None


def defaults(source):
    """(line, name) for every place this source supplies a basis nobody stated."""
    found = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            spec = node.args
            positional = spec.posonlyargs + spec.args
            pairs = list(zip(positional[len(positional) - len(spec.defaults):], spec.defaults))
            pairs += [(arg, value) for arg, value in zip(spec.kwonlyargs, spec.kw_defaults) if value is not None]
            found += [(arg.lineno, arg.arg) for arg, _ in pairs if arg.arg in BASES]
        elif isinstance(node, ast.ClassDef):
            found += [(item.lineno, item.target.id) for item in node.body
                      if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name)
                      and item.target.id in BASES and item.value is not None]
        elif isinstance(node, ast.Call) and node.args:
            first = _constant(node.args[0])
            if (isinstance(node.func, ast.Attribute) and node.func.attr in ('get', 'pop', 'setdefault')
                    and first in BASES and len(node.args) > 1):
                found.append((node.lineno, first))
            elif first in OPTIONS and any(keyword.arg == 'default' for keyword in node.keywords):
                found.append((node.lineno, first))
    return sorted(found)


def violations(root):
    return [f'{path.relative_to(root)}:{line}: {name} has a default; {FIX}'
            for directory in SOURCES
            for path in sorted((root / directory).rglob('*.py'))
            if not {'.venv', 'node_modules'} & set(path.parts)
            for line, name in defaults(path.read_text())]


if __name__ == '__main__':
    problems = violations(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT)
    print('\n'.join(problems), file=sys.stderr)
    sys.exit(1 if problems else 0)
