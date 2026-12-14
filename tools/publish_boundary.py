"""Refuse to publish anything that is not reviewed software or an invented input.

Every tracked path must fall in a declared software location. A new kind of
file is admitted by changing the policy below in the same commit, where the
reviewer sees it. `--checkout` additionally refuses a mixed working tree, so a
landing can only start from a checkout that holds nothing but the repository.

The policy looks at paths, never content: it cannot tell an invented fixture
from a private one that was saved under a fixture name.
"""
import argparse
from pathlib import Path, PurePosixPath
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PRIVATE_HOME = 'the private planning directory outside this repository'

ROOT_FILES = {'.gitignore', 'AGENTS.md', 'README.md', 'source-manifest.json'}
COMPONENTS = {'shared', 'broker', 'docs', 'tools'}
SOURCE_SUFFIXES = {'.rs', '.py', '.js', '.jsx', '.mjs', '.ts', '.tsx', '.css', '.html',
                   '.sh', '.toml', '.md', '.lock', '.lean'}
SOURCE_NAMES = {'.gitignore', '.node-version', '.python-version', 'land',
                'package.json', 'package-lock.json', 'tsconfig.json',
                'export-receipt.json', 'node_toolchain.json',
                'lean-toolchain', 'lake-manifest.json',
                'THIRD_PARTY_NOTICES.txt', 'NOTICE.txt'}
INPUT_SUFFIXES = {'.csv', '.json', '.jsonl', '.yaml', '.proptest-regressions'}
INPUT_DIRECTORIES = {'fixtures', 'golden_fixtures', 'kaplan_fixtures', 'score_goldens',
                     'examples', 'data', 'tests'}


def violation(name):
    """Why a tracked path is outside the publishable policy, or None."""
    path = PurePosixPath(name)
    if len(path.parts) == 1:
        if name in ROOT_FILES:
            return None
        return (f'only {sorted(ROOT_FILES)} live at the repository root; move it to '
                f'{PRIVATE_HOME}, or into shared/, broker/, docs/ or tools/ if it is reviewed software')
    if path.parts[0] not in COMPONENTS:
        return (f'{path.parts[0]}/ is not a software component; move it to {PRIVATE_HOME}, '
                'or add the component to COMPONENTS in tools/publish_boundary.py')
    if path.name in SOURCE_NAMES or path.suffix in SOURCE_SUFFIXES:
        return None
    if path.suffix in INPUT_SUFFIXES:
        if INPUT_DIRECTORIES.intersection(path.parts[:-1]):
            return None
        return (f'{path.suffix} inputs are published only from {sorted(INPUT_DIRECTORIES)} directories; '
                f'move an invented input into one of them and anything real to {PRIVATE_HOME}')
    return (f'{path.suffix or path.name} is not a publishable file type; move it to {PRIVATE_HOME}, '
            'or add the type to tools/publish_boundary.py in this commit if it is reviewed software')


def git(root, *arguments):
    output = subprocess.run(['git', '-C', str(root), *arguments, '-z'], check=True,
                            capture_output=True, text=True).stdout
    return [name for name in output.split('\0') if name]


def tracked_violations(root):
    return [(name, reason) for name in git(root, 'ls-files')
            if (reason := violation(name)) is not None]


def checkout_violations(root):
    """Files a wholesale `git add` could sweep up, including locally hidden ones."""
    found = [(name, f'untracked file in the software checkout; move it to {PRIVATE_HOME}, '
                    'or commit it on its own reviewed branch')
             for name in git(root, 'ls-files', '--others', '--exclude-standard')]
    common = subprocess.run(['git', '-C', str(root), 'rev-parse', '--path-format=absolute', '--git-common-dir'],
                            check=True, capture_output=True, text=True).stdout.strip()
    exclude = Path(common)/'info/exclude'
    if exclude.is_file():
        found += [(name, f'hidden only by {exclude}; a local ignore rule does not make a checkout '
                         f'publishable. Move it to {PRIVATE_HOME}')
                  for name in git(root, 'ls-files', '--others', '--ignored', f'--exclude-from={exclude}')]
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT)
    parser.add_argument('--checkout', action='store_true',
                        help='also refuse untracked and locally hidden files (used before a landing)')
    arguments = parser.parse_args()
    found = tracked_violations(arguments.root)
    if arguments.checkout:
        found += checkout_violations(arguments.root)
    for name, reason in found:
        print(f'publish boundary: {name}: {reason}', file=sys.stderr)
    return 1 if found else 0


if __name__ == '__main__':
    sys.exit(main())
