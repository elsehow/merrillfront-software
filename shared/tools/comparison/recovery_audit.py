"""Audit a complete, expanded recovery in a separate process before ranking.

The collector still uses its original frozen adapter and comparator. This
supplemental gate neither imports that adapter nor changes the study design.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from .contract import digest
from .native_audit import audit, selected_validation, sha
from .study import read_sealed, write


def rows(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()]


def check_files(folder, expected):
    for name, value in expected.items():
        path = folder / name
        if path.parent != folder or path.is_symlink() or sha(path) != value:
            raise ValueError('recovery artifact hash/path mismatch')


def score_hash(folder):
    # The original worker hashes score.jsonl.gz, and removes its temporary
    # expansion before recording expanded_file_sha256 for the other files.
    h = hashlib.sha256()
    with gzip.open(folder / 'score.jsonl.gz', 'rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def audit_recovery(root, design, execution, full_validation):
    root = Path(root)
    if execution['design_sha256'] != design['content_sha256']:
        raise ValueError('recovery design differs')
    partitions = execution['batch_worlds']
    worlds = [w for batch in partitions for w in batch]
    if (worlds != design['world_ids'] or len(set(worlds)) != len(worlds)
            or not partitions or any(len(batch) < 2 for batch in partitions)):
        raise ValueError('recovery partition differs from complete ordered study')
    selected_validation(full_validation, [design['reference'], design['candidate']])
    complete_path = root / 'complete.json'
    complete_hash = sha(complete_path)
    complete = json.loads(complete_path.read_text())
    expected = {f'batch-{i:04d}' for i in range(len(partitions))}
    if (complete['execution_sha256'] != execution['content_sha256']
            or complete['analysis_performed'] is not False
            or complete['batches'] != len(partitions)
            or set(complete['checkpoints']) != expected):
        raise ValueError('complete recovery required before audit')
    reports = {}
    for index, batch in enumerate(partitions):
        folder = root / f'batch-{index:04d}'
        checkpoint_path = folder / 'complete.json'
        checkpoint_hash = sha(checkpoint_path)
        if checkpoint_hash != complete['checkpoints'][folder.name]:
            raise ValueError('changed recovery checkpoint')
        checkpoint = json.loads(checkpoint_path.read_text())
        if (checkpoint['execution_sha256'] != execution['content_sha256']
                or checkpoint['index'] != index or checkpoint['world_ids'] != batch):
            raise ValueError('recovery checkpoint identity differs')
        files = checkpoint['expanded_file_sha256']
        required = {'validation.jsonl'}
        for arm in (design['reference'], design['candidate']):
            required.update({f'scores.{arm}.csv', f'scores.{arm}.csv.provenance.json'})
        if not required.issubset(files) or 'score.jsonl.gz' not in checkpoint['files']:
            raise ValueError('checkpoint does not bind all audited inputs')
        check_files(folder, checkpoint['files'])
        check_files(folder, files)
        if score_hash(folder) != sha(folder / 'score.jsonl'):
            raise ValueError('expanded native output differs from checkpoint')
        report = audit(folder, dict(design, world_ids=batch), rows(folder / 'validation.jsonl'))
        check_files(folder, files)
        check_files(folder, checkpoint['files'])
        if sha(checkpoint_path) != checkpoint_hash:
            raise ValueError('checkpoint changed during audit')
        reports[folder.name] = report
    if sha(complete_path) != complete_hash:
        raise ValueError('completion changed during audit')
    return dict(kind='complete_recovery_supplemental_audit', schema_version=1,
                status='pass', design_sha256=design['content_sha256'],
                execution_sha256=execution['content_sha256'], complete_sha256=complete_hash,
                full_validation_sha256=digest(full_validation), batches=reports,
                paired_worlds=len(worlds), auditor_sha256=sha(__file__),
                ranking_performed=False, execution_authority=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('root', 'design', 'execution', 'validation', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise ValueError('audit output already exists')
    report = audit_recovery(args.root, read_sealed(args.design),
                            read_sealed(args.execution), rows(args.validation))
    write(args.output, report)
    print('Complete recovery audit passed; no ranking performed.')


if __name__ == '__main__':
    main()
