"""What `check.py` must refuse: `python3 -m unittest discover tools`."""
import shutil
import tempfile
import unittest
from pathlib import Path

from check import SPEC, UNPROVED, imports, misplaced, specification, translated


class Refuses(unittest.TestCase):
    def test_what_is_published(self):
        for name in ('.gitignore', 'README.md', 'shared/crates/forecast/src/lib.rs', 'shared/data/life-events/hazards.yaml', 'shared/spec/lean-toolchain',
                     'shared/spec/lake-manifest.json', 'shared/crates/forecast/tests/fixtures/positions.csv', 'tools/land', 'docs/interfaces.md'):
            self.assertFalse(misplaced(name), name)
        for name in ('transactions.csv', 'paper.pdf', 'resume.md', '.setup/tool/archive.tar.gz', 'shared/crates/forecast/src/holdings.csv',
                     'shared/tools/report.xml', 'docs/statement.pdf', 'shared/static/screenshot.png', 'shared/state/selection.json', 'private/notes.md',
                     'shared/data/check', 'shared/package.json', 'shared/static/app.js'):
            self.assertTrue(misplaced(name), name)

    def test_the_words_and_only_the_words(self):
        self.assertEqual(UNPROVED.findall('axiom foo : True := by sorry'), ['axiom', 'sorry'])
        self.assertEqual(UNPROVED.findall('@[implemented_by f] opaque g; by native_decide; (sorry).elim; X.sorry'),
                         ['implemented_by', 'opaque', 'native_decide', 'sorry', 'sorry'])
        self.assertEqual(UNPROVED.findall("the standard axioms; sorryAx; my_axiom; opaque_x; sorry'"), [])

    def test_only_the_header_is_read(self):
        self.assertEqual([*imports('-- generated\nmodule\npublic import all A.B\nimport C\n\n/-!\nimport D\n-/\nimport E\n')], ['A.B', 'C'])

    def test_a_law_that_reads_the_program_and_a_file_nobody_builds(self):
        with tempfile.TemporaryDirectory() as at:
            for name, source in {'Merrillfront': 'import Merrillfront.Law.Return', 'Merrillfront/Law/Return': 'module\nimport Merrillfront.Program.Tax',
                                 'Merrillfront/Program/Tax': 'module', 'Merrillfront/Law/Example': 'module\n-- sorry'}.items():
                path = Path(at, f'{name}.lean')
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
            self.assertEqual(sorted(specification(Path(at))), [
                'Merrillfront.Law.Example: the build does not reach it',
                'Merrillfront.Law.Return: the law imports Merrillfront.Program.Tax',
                'Merrillfront/Law/Example.lean:2: sorry',
            ])

    def test_rust_changed_since_it_was_translated(self):
        with tempfile.TemporaryDirectory() as at:
            at = Path(at)
            for part in 'taxes/src', 'household/src', 'Merrillfront':
                shutil.copytree(SPEC / part, at / part)
            self.assertEqual([*translated(at)], [])
            changed = ['household: changed since it was translated. Run `sh shared/spec/extract.sh`']
            for name in 'household/src/rule.rs', 'household/src/new.rs', 'Merrillfront/Program/Extracted/Household.lean':
                before = (at / name).read_text() if (at / name).exists() else ''
                (at / name).write_text(before + '\n')
                self.assertEqual([*translated(at)], changed, name)
                (at / name).write_text(before) if before else (at / name).unlink()


if __name__ == '__main__':
    unittest.main()
