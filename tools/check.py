"""Every check there is, all of them run and each failure named: `python3 tools/check.py`. A landing runs it too.

* Only reviewed software and invented inputs are here (`misplaced`).
* The Lean assumes nothing that it does not prove, builds all of itself, and the law reads nothing of the program.
* The Lean translated from the Rust is of the Rust that is here (`translated`).
* The Rust is formatted, has no lint, and its tests pass.
"""
import os
import re
import subprocess
import sys
import tomllib
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / 'shared/spec'
SOURCES = {'.rs', '.py', '.sh', '.toml', '.md', '.lock', '.lean'}
NAMED = {'.gitignore', 'land', 'lean-toolchain', 'lake-manifest.json', 'THIRD_PARTY_NOTICES.txt', 'NOTICE.txt'}
INPUTS = {'.csv', '.json', '.yaml'}
INPUTS_IN = {'data', 'tests'}
UNPROVED = re.compile(r"(?<![\w'!?])(axiom|sorry|native_decide|opaque|implemented_by)(?![\w'!?])")
# All that a check is told of the machine it runs on, so no credential or private path reaches one.
TOLD = 'PATH HOME TMPDIR LANG LC_ALL TZ CARGO_HOME RUSTUP_HOME ELAN_HOME XDG_CACHE_HOME LD_LIBRARY_PATH'.split()


def misplaced(name):
    """Whether a file is of a kind, or in a place, that is not published."""
    path = Path(name)
    if len(path.parts) == 1:
        return name not in ('.gitignore', 'AGENTS.md', 'README.md')
    if path.parts[0] not in ('shared', 'docs', 'tools'):
        return True
    if path.name in NAMED or path.suffix in SOURCES:
        return False
    return path.suffix not in INPUTS or INPUTS_IN.isdisjoint(path.parts[:-1])


def files(*options):
    return subprocess.run(['git', 'ls-files', '-z', *options], cwd=ROOT, check=True, capture_output=True, text=True).stdout.split('\0')[:-1]


def published(landing):
    """What must not go out: from a checkout that lands, whatever Git does not track either."""
    yield from (f'{name}: not a place or a kind of file that is published' for name in files() if misplaced(name))
    if landing:
        common = subprocess.run(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'], cwd=ROOT, check=True, capture_output=True, text=True)
        exclude = Path(common.stdout.strip(), 'info/exclude')
        yield from (f'{name}: not tracked' for name in files('--others', '--exclude-standard'))
        if exclude.is_file():
            yield from (f'{name}: hidden only by {exclude}' for name in files('--others', '--ignored', f'--exclude-from={exclude}'))


def imports(source):
    """What a Lean file imports: its header, and not what a comment after it says."""
    for line in source.splitlines():
        found = re.match(r'(?:(?:public|meta|private) )*import (?:all )?(\S+)', line)
        if found:
            yield found[1]
        elif line.strip() and line != 'module' and not line.startswith('--'):
            return


def specification(spec):
    sources = {path.relative_to(spec): path.read_text() for path in spec.rglob('*.lean') if not {'.lake', 'target'} & set(path.parts)}
    read = {'.'.join(path.with_suffix('').parts): set(imports(source)) for path, source in sources.items()}
    for path, source in sources.items():
        yield from (f'{path}:{n}: {word}' for n, line in enumerate(source.splitlines(), 1) for word in UNPROVED.findall(line))
    for name, imported in read.items():
        if name.startswith('Merrillfront.Law.'):
            yield from (f'{name}: the law imports {other}' for other in imported if other.startswith('Merrillfront.Program'))
    left, reached = ['Merrillfront', 'Coverage'], set()
    while left:
        name = left.pop()
        if name in read and name not in reached:
            reached.add(name)
            left.extend(read[name])
    yield from (f'{name}: the build does not reach it' for name in read.keys() - reached)


def translated(spec):
    """A proof is about the Lean that `extract.sh` translated from a crate, and it recorded the hash of both."""
    for crate, lean in (('taxes', 'Merrillfront/Law/Extracted/Taxes.lean'), ('household', 'Merrillfront/Program/Extracted/Household.lean')):
        now = {str(path.relative_to(spec)): sha256(path.read_bytes()).hexdigest() for path in [*(spec / crate / 'src').rglob('*.rs'), spec / lean]}
        if now != tomllib.loads((spec / lean).with_suffix('.sha256.toml').read_text()):
            yield f'{crate}: changed since it was translated. Run `sh shared/spec/extract.sh`'


def commands():
    shared = ROOT / 'shared'
    yield ROOT, 'python3 -m unittest discover tools'
    yield SPEC, 'lake --wfail build'
    for at in (shared, SPEC / 'taxes', SPEC / 'household'):
        yield at, 'cargo fmt --all --check'
        yield at, 'cargo clippy --locked --workspace --all-targets -- -D warnings'
        yield at, 'cargo test --locked --workspace'


def environment():
    told = {key: os.environ[key] for key in TOLD if key in os.environ}
    recorded = Path.home() / '.local/merrillfront-tools/path.txt'
    if recorded.is_file():
        told['PATH'] = f"{recorded.read_text().strip()}:{told['PATH']}"
    fast = {f'CARGO_PROFILE_{profile}_{key}': value for profile in ('DEV', 'TEST') for key, value in (('OPT_LEVEL', '2'), ('DEBUG', '0'))}
    return told | fast | {'CARGO_NET_OFFLINE': 'true', 'CARGO_INCREMENTAL': '0'}


def main(landing):
    failed = [*published(landing), *specification(SPEC), *translated(SPEC)]
    for at, command in commands():
        print('Checking:', at.relative_to(ROOT), command, flush=True)
        if subprocess.run(command.split(), cwd=at, env=environment()).returncode:
            failed.append(f'{at.relative_to(ROOT)}: {command}')
    for failure in failed:
        print('FAILED:', failure, file=sys.stderr)
    return bool(failed)


if __name__ == '__main__':
    sys.exit(main('--landing' in sys.argv))
