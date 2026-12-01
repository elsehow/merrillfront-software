"""Copy an exact, reviewed software allowlist into a fresh history-free tree.

The review manifest is private migration evidence, not an automatic privacy
classifier. No Git enumeration, ignored-file copying, symlink following, or
permission inference from a filename. Build outputs are rebuilt after export.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import tempfile

SCOPES = {'software', 'invented_fixture', 'public_dataset', 'reviewed_documentation'}
FORBIDDEN = {'.git', '.env', '.venv', 'node_modules', 'target', '__pycache__',
             '.aws', '.ssh', '.codex', '.agents', '.tk', '.beads'}


def restricted(name):
    """The selected development distribution uses independent observations."""
    return (name.startswith(('data/vendor/', 'data/calibration/',
                             'crates/market/data/', 'crates/home-cost/data/'))
            or name == 'crates/sim/data/disability/termination.toml')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_file(root, name):
    if isinstance(name, str) and restricted(name):
        raise ValueError('Restricted datasets stay outside development exports')
    path = PurePosixPath(name)
    if (not isinstance(name, str) or not name or path.is_absolute()
            or any(p in ('..','.') or p in FORBIDDEN or p.startswith('.env.') for p in path.parts)
            or str(path) != name or name == 'export-receipt.json' or '\\' in name):
        raise ValueError('Unsafe or private export path')
    candidate = root.joinpath(*path.parts)
    current = root
    for part in path.parts:
        current = current/part
        if current.is_symlink():
            raise ValueError('Export does not follow symlinks')
    if not candidate.is_file() or not candidate.resolve().is_relative_to(root):
        raise ValueError('Reviewed source is missing or outside the selected tree')
    return candidate


def reviewed(root, manifest):
    root = Path(root).resolve()
    if (set(manifest) != {'schema_version','review_complete','files'}
            or manifest['schema_version'] != 1 or manifest['review_complete'] is not True
            or not isinstance(manifest['files'], dict) or not manifest['files']):
        raise ValueError('An explicit complete export review is required')
    result = []
    for name, entry in sorted(manifest['files'].items()):
        if (not isinstance(entry,dict)
                or set(entry) != {'sha256','classification','review','provenance','redistribution'}
                or entry['classification'] not in SCOPES
                or any(not isinstance(entry[k],str) or not entry[k].strip()
                       for k in ('sha256','review','provenance','redistribution'))):
            raise ValueError('Every exported file needs a disposition and provenance review')
        path = source_file(root,name)
        data = path.read_bytes()
        if sha(data) != entry['sha256']:
            raise ValueError(f'Reviewed source changed: {name}')
        result.append((name,path,entry))
    return result


def export(root, manifest_path, destination):
    root=Path(root).resolve(); destination=Path(destination).absolute()
    if (destination.exists() or destination.is_symlink()
            or destination.resolve().is_relative_to(root)):
        raise ValueError('Export requires a new destination outside the source tree')
    manifest_bytes=Path(manifest_path).read_bytes()
    manifest=json.loads(manifest_bytes)
    rows=reviewed(root,manifest)
    destination.parent.mkdir(parents=True,exist_ok=True)
    receipt=dict(schema_version=1,kind='reviewed_software_export',
                 review_sha256=sha(manifest_bytes),git_history_included=False,files={})
    with tempfile.TemporaryDirectory(dir=destination.parent,prefix='.reviewed-export-') as temp:
        staged=Path(temp)/'tree';staged.mkdir(mode=0o700)
        for name,path,entry in rows:
            data=path.read_bytes()
            if sha(data) != entry['sha256']:
                raise ValueError(f'Source changed while exporting: {name}')
            output=staged/name;output.parent.mkdir(parents=True,exist_ok=True)
            with output.open('xb') as f: f.write(data)
            output.chmod(0o755 if path.stat().st_mode & 0o111 else 0o644)
            receipt['files'][name]=dict(sha256=entry['sha256'],classification=entry['classification'])
        # Recheck the whole review, including originals read earlier in the copy.
        reviewed(root,manifest)
        if Path(manifest_path).read_bytes() != manifest_bytes:
            raise ValueError('Export review changed during copying')
        (staged/'export-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
        if destination.exists(): raise ValueError('Export destination appeared during copying')
        staged.rename(destination)
    return receipt


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,required=True)
    parser.add_argument('--review',type=Path,required=True)
    parser.add_argument('--destination',type=Path)
    args=parser.parse_args()
    if args.destination is None:
        rows=reviewed(args.source,json.loads(args.review.read_text()))
        print(json.dumps(dict(valid=True,files=len(rows),exported=False)))
    else:
        result=export(args.source,args.review,args.destination)
        print(json.dumps(dict(exported=True,files=len(result['files']),git_history_included=False)))


if __name__=='__main__': main()
