"""Only the three runtime readers may read the mode variable."""
import importlib.util
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location('mode_reads', Path(__file__).with_name('mode_reads.py'))
reads = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reads)


@pytest.mark.parametrize('source', [
    "import os\nif os.environ.get('MERRILLFRONT_MODE') != 'demo': raise ValueError",
    "import os\nlive = os.environ.get('MERRILLFRONT_MODE', 'private') == 'private'",
    "import os\nmode = os.getenv('MERRILLFRONT_MODE')",
    "import os\nmode = os.environ['MERRILLFRONT_MODE']",
])
def test_each_old_python_idiom_is_found(source):
    assert reads.python_reads(source)


@pytest.mark.parametrize('source', [
    "env['MERRILLFRONT_MODE'] = 'demo'",
    "env.update(MERRILLFRONT_MODE='demo')",
    "ALLOWED = {'MERRILLFRONT_MODE', 'MERRILLFRONT_PLAN'}",
    "from tools.runtime import mode\nlive = mode() == 'private'",
])
def test_setting_the_mode_for_a_child_process_is_not_a_read(source):
    assert reads.python_reads(source) == []


def test_rust_reads_are_found_and_child_environments_are_not():
    assert reads.rust_reads('ensure!(std::env::var("MERRILLFRONT_MODE").as_deref() == Ok("demo"));') == [1]
    assert reads.rust_reads('let set = std::env::var_os("MERRILLFRONT_MODE").is_some();') == [1]
    assert reads.rust_reads('command.env("MERRILLFRONT_MODE", "demo");') == []
    assert reads.rust_reads('"Synthetic-data executable requires MERRILLFRONT_MODE=demo"') == []


def test_the_error_names_the_file_the_line_and_the_reader(tmp_path):
    for name, source in {
            'shared/tools/invented.py': "import os\n\nlive = os.environ.get('MERRILLFRONT_MODE') == 'private'\n",
            'shared/crates/invented/src/main.rs': 'fn main() {\n    std::env::var("MERRILLFRONT_MODE");\n}\n',
            'shared/tools/runtime.py': "import os\nvalue = os.environ.get('MERRILLFRONT_MODE')\n",
            'shared/tools/test_invented.py': "import os\nvalue = os.environ['MERRILLFRONT_MODE']\n"}.items():
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
    assert reads.violations(tmp_path) == [
        "shared/tools/invented.py:3: reads MERRILLFRONT_MODE directly; call mode() or stated_mode() from this "
        "package's runtime module, which validates the value",
        'shared/crates/invented/src/main.rs:2: reads MERRILLFRONT_MODE directly; call '
        'domain::RuntimeMode::current(), which validates the value']


def test_this_repository_has_one_reader_per_runtime():
    assert reads.violations(reads.ROOT) == []
    for name in reads.READERS:
        assert (reads.ROOT / name).is_file()
