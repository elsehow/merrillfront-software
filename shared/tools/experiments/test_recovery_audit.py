"""Complete-recovery gate tests using invented exports, never reserved worlds."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.recovery_audit import audit_recovery
from tools.experiments import test_native_intake_audit as fixtures


class RecoveryAudit(unittest.TestCase):
    def setUp(self):
        fixture = fixtures.NativeIntakeAudit()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        fixture.run_audit()
        self.root = fixture.root / 'recovery'
        self.root.mkdir()
        self.design = seal(dict(fixture.design, world_ids=[991, 992, 993, 994]))
        self.validation = fixture.validations
        self.execution = seal(dict(design_sha256=self.design['content_sha256'],
                                   batch_worlds=[[991, 992], [993, 994]]))
        for index in range(2):
            folder = self.root / f'batch-{index:04d}'
            folder.mkdir()
            for source in fixture.root.iterdir():
                if source.is_file():
                    shutil.copy2(source, folder / source.name)
            if index:
                for path in folder.iterdir():
                    if path.suffix in ('.csv', '.jsonl'):
                        path.write_text(path.read_text().replace('991', '993').replace('992', '994'))
                for arm in ('a', 'b'):
                    receipt_path = folder / f'scores.{arm}.csv.provenance.json'
                    receipt = json.loads(receipt_path.read_text())
                    receipt['retained_scores']['sha256'] = sha(folder / f'scores.{arm}.csv')
                    receipt_path.write_text(json.dumps(receipt))
            (folder / 'validation.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in self.validation))
        self.bind_files()

    def bind_files(self):
        checkpoints = {}
        for index, worlds in enumerate(self.execution['batch_worlds']):
            folder = self.root / f'batch-{index:04d}'
            with gzip.open(folder / 'score.jsonl.gz', 'wb') as stream:
                stream.write((folder / 'score.jsonl').read_bytes())
            checkpoint = dict(index=index, world_ids=worlds,
                              execution_sha256=self.execution['content_sha256'],
                              files={'score.jsonl.gz': sha(folder / 'score.jsonl.gz')},
                              expanded_file_sha256={p.name: sha(p) for p in folder.iterdir()
                                                    if p.name not in ('complete.json', 'score.jsonl', 'score.jsonl.gz')})
            (folder / 'complete.json').write_text(json.dumps(checkpoint))
            checkpoints[folder.name] = sha(folder / 'complete.json')
        (self.root / 'complete.json').write_text(json.dumps(dict(
            execution_sha256=self.execution['content_sha256'], analysis_performed=False,
            batches=2, checkpoints=checkpoints)))

    def run_audit(self):
        return audit_recovery(self.root, self.design, self.execution, self.validation)

    def test_complete_valid_recovery(self):
        result = self.run_audit()
        self.assertEqual(result['paired_worlds'], 4)
        self.assertEqual(len(result['batches']), 2)
        self.assertFalse(result['ranking_performed'])

    def test_late_batch_outcome_drift_even_with_valid_hashes(self):
        path = self.root / 'batch-0001/score.jsonl'
        rows = [json.loads(s) for s in path.read_text().splitlines()]
        rows[0]['path_outcomes']['paths'][0]['observation']['flexible_paid_usd'] += 5e-9
        path.write_text(''.join(json.dumps(r)+'\n' for r in rows))
        self.bind_files()
        with self.assertRaisesRegex(ValueError, 'flexible spending differs'):
            self.run_audit()

    def test_full_validation_duplicates_rejected(self):
        self.validation.append(deepcopy(self.validation[0]))
        with self.assertRaisesRegex(ValueError, 'duplicate selected validation'):
            self.run_audit()

    def test_expanded_output_must_match_original_compressed_checkpoint(self):
        path = self.root / 'batch-0000/score.jsonl'
        path.write_text(path.read_text() + '\n')
        with self.assertRaisesRegex(ValueError, 'expanded native output differs'):
            self.run_audit()

    def test_missing_reordered_repeated_worlds_rejected(self):
        for partitions in ([[991, 992]], [[993, 994], [991, 992]], [[991, 992], [991, 992]]):
            with self.subTest(partitions=partitions):
                execution = seal(dict(self.execution, batch_worlds=partitions))
                with self.assertRaisesRegex(ValueError, 'partition differs'):
                    audit_recovery(self.root, self.design, execution, self.validation)

    def test_unbound_input_and_changed_checkpoint_rejected(self):
        path = self.root / 'batch-0000/complete.json'
        checkpoint = json.loads(path.read_text())
        del checkpoint['expanded_file_sha256']['validation.jsonl']
        path.write_text(json.dumps(checkpoint))
        with self.assertRaisesRegex(ValueError, 'changed recovery checkpoint'):
            self.run_audit()
        complete_path = self.root / 'complete.json'
        complete = json.loads(complete_path.read_text())
        complete['checkpoints']['batch-0000'] = sha(path)
        complete_path.write_text(json.dumps(complete))
        with self.assertRaisesRegex(ValueError, 'bind all audited inputs'):
            self.run_audit()

    def test_cli_failure_has_no_success_receipt_and_success_is_exclusive(self):
        parent = self.root.parent
        for name, value in [('design', self.design), ('execution', self.execution)]:
            (parent / (name+'.json')).write_text(json.dumps(value))
        validation = parent / 'validation.jsonl'
        validation.write_text(''.join(json.dumps(r)+'\n' for r in self.validation))
        output = parent / 'audit.json'
        command = [sys.executable, '-m', 'tools.comparison.recovery_audit',
                   '--root', str(self.root), '--design', str(parent/'design.json'),
                   '--execution', str(parent/'execution.json'), '--validation', str(validation),
                   '--output', str(output)]
        complete = self.root / 'complete.json'
        saved = complete.read_bytes()
        complete.unlink()
        run = lambda: subprocess.run(command, capture_output=True, text=True)
        self.assertNotEqual(run().returncode, 0)
        self.assertFalse(output.exists())
        complete.write_bytes(saved)
        result = run()
        self.assertEqual(result.returncode, 0, result.stderr)
        saved = output.read_bytes()
        self.assertNotEqual(run().returncode, 0)
        self.assertEqual(output.read_bytes(), saved)


if __name__ == '__main__':
    unittest.main()
