#!/usr/bin/env python3
"""Stage source-relative inputs for the native One Tool study command."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'tools/facts'))
from opening import PlanLoader, rebase_references
from tools import runtime
import yaml


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def draft():
    return json.loads(runtime.private_file('MERRILLFRONT_CAPACITY_RECIPE').read_text())


def _native(binary, *arguments):
    result = subprocess.run([str(binary), 'study-tools', *map(str, arguments)],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if result.returncode:
        raise ValueError(result.stderr.strip() or 'Native study command failed')
    print(result.stdout, end='')


def prepare(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be empty; create a new study instead of replacing evidence')
    recipe = json.loads(args.recipe.read_text()) if args.recipe else draft()
    model = runtime.private_file('MERRILLFRONT_LIFE_MODEL')
    source = yaml.load(args.plan.read_text(), Loader=PlanLoader)
    rebase_references(source, args.plan, out)
    (out / 'source.yaml').write_text(yaml.safe_dump(source, sort_keys=False))
    (out / 'recipe.json').write_text(json.dumps(recipe, indent=2) + '\n')
    (out / 'calibration.toml').write_bytes(runtime.calibration())
    (out / 'lifecycle.yaml').write_bytes(runtime.private_file('MERRILLFRONT_DESCENDANT_TEMPLATE').read_bytes())
    revision = getattr(args, 'source_revision', None)
    options = ['--source-revision', revision] if revision else []
    _native(runtime.binary('finplan'), 'stage', '--directory', out, '--model', model, *options)


def verify(out, manifest):
    out = out.resolve()
    for name, digest in manifest['files'].items():
        path = (out / name).resolve()
        if not path.is_relative_to(out) or sha(path) != digest:
            raise ValueError(f'frozen input changed: {name}')


def run(args):
    flags = ['--smoke'] if args.smoke else []
    if getattr(args, 'exploratory', False):
        flags.append('--exploratory')
    subprocess.run([str(args.bin.resolve()), 'study-tools', 'run', '--out', args.out,
                    '--bin', args.bin, '--phase', args.phase, '--working-directory', ROOT, *flags],
                   check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True)
    p = sub.add_parser('draft')
    p.set_defaults(action=lambda _: print(json.dumps(draft(), indent=2)))
    p = sub.add_parser('prepare')
    p.add_argument('--plan', type=Path, required=True)
    p.add_argument('--recipe', type=Path)
    p.add_argument('--source-revision', help='Input source revision when staging an exported checkout without Git metadata')
    p.add_argument('--out', type=Path, required=True)
    p.set_defaults(action=prepare)
    p = sub.add_parser('run')
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--bin', type=Path, required=True)
    p.add_argument('--phase', choices=['search', 'validation'], required=True)
    p.add_argument('--smoke', action='store_true')
    p.add_argument('--exploratory', action='store_true',
        help='run search diagnostics without household risk criteria; never selects a recommendation')
    p.set_defaults(action=run)
    args = parser.parse_args()
    args.action(args)


if __name__ == '__main__':
    main()
