"""Package an explicitly reviewed clean export; never enumerate a Git checkout.

The old native-benchmark packer included restricted market inputs. Its implicit
allowlist is retired. Every file now requires the shared export review, and
restricted datasets are excluded even if accidentally listed in that review.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.migration.export import export, reviewed, restricted


def bundle(destination, review, source=ROOT):
    destination, source = Path(destination).absolute(), Path(source).resolve()
    if destination.exists() or destination.is_symlink():
        raise ValueError('Bundle output must be new')
    if destination.resolve().is_relative_to(source):
        raise ValueError('Bundle output must be outside the source tree')
    manifest = json.loads(Path(review).read_text())
    rows = reviewed(source, manifest)
    if any(restricted(name) for name, _, _ in rows):
        raise ValueError('Restricted datasets stay outside development bundles')
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent, prefix='.reviewed-bundle-') as tmp:
        tree = Path(tmp)/'tree'
        receipt = export(source, review, tree)
        archive_path = Path(tmp)/'source.tar.gz'
        with tarfile.open(archive_path, 'w:gz') as archive:
            for name in sorted([*receipt['files'], 'export-receipt.json']):
                archive.add(tree/name, arcname=name, recursive=False)
        digest = hashlib.sha256(archive_path.read_bytes()).hexdigest()
        # Publish without replacing an output created by another process.
        os.link(archive_path, destination)
    return dict(bundle_sha256=digest, files=len(receipt['files']),
                review_sha256=receipt['review_sha256'], bundle=str(destination))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--review', type=Path, required=True)
    parser.add_argument('--source', type=Path, default=ROOT)
    args = parser.parse_args()
    print(json.dumps(bundle(args.output, args.review, args.source)))
