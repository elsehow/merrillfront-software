"""The Lean specification's layers depend one way only.

`shared/spec/Merrillfront` has four layers, from the bottom: Core (exact
accounting and its proved Rust), Law (tax treatments and schedules), Household
(a household's facts and elections) and Simulator (its components and events).
A file may import from its own layer and the layers below it, never above, and
every file is in a layer. Only the import lines at the head of each file are
read; nothing is built.
"""
from pathlib import Path

SPEC = Path(__file__).resolve().parents[1]/'shared/spec/Merrillfront'
LAYERS = ('Core', 'Law', 'Household', 'Simulator')


def imports(text):
    """The modules a Lean file imports: the import lines of its header."""
    found = []
    for line in text.splitlines():
        words = line.split()
        if not words or words[0] == 'module' or words[0].startswith('--'):
            continue
        while words and words[0] in ('public', 'meta', 'private'):
            words = words[1:]
        if len(words) < 2 or words[0] != 'import':
            break
        found.append(words[1])
    return found


def violations(spec):
    """Each file outside a layer, and each import of a higher layer or of a
    spec module in no layer."""
    problems = []
    for path in sorted(spec.rglob('*.lean')):
        relative = path.relative_to(spec)
        layer = relative.parts[0] if len(relative.parts) > 1 else None
        if layer not in LAYERS:
            problems.append(f'{relative}: in no layer; move it under one of {", ".join(LAYERS)}')
            continue
        for module in imports(path.read_text()):
            parts = module.split('.')
            if parts[0] != 'Merrillfront':
                continue
            target = parts[1] if len(parts) > 2 else None
            if target not in LAYERS:
                problems.append(f'{relative}: imports {module}, which is in no layer')
            elif LAYERS.index(target) > LAYERS.index(layer):
                problems.append(f'{relative}: {layer} imports {module}, from {target}, a higher layer')
    return problems


def write(root, files):
    for name, text in files.items():
        path = root/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


def test_no_layer_imports_a_higher_one():
    assert list(SPEC.rglob('*.lean')), 'the check must read the real specification'
    assert violations(SPEC) == []


def test_a_lower_layer_importing_a_higher_one_is_named(tmp_path):
    write(tmp_path, {
        'Core/Ledger/Spec.lean': 'module\n\npublic import Mathlib.Data.Nat.Notation\n'
                                 'public import Merrillfront.Simulator.Death.Spec\n',
        'Law/Treatment.lean': 'module\n\npublic import Merrillfront.Core.Ledger.Spec\n'
                              'public import Merrillfront.Household.Spec\n',
        'Household/Spec.lean': 'module\n\npublic import Merrillfront.Law.Treatment\n',
        'Simulator/Death/Spec.lean': 'module\n\npublic import Merrillfront.Household.Spec\n'
                                     'public import Merrillfront.Core.Ledger.Spec\n',
    })
    assert violations(tmp_path) == [
        'Core/Ledger/Spec.lean: Core imports Merrillfront.Simulator.Death.Spec, from Simulator, a higher layer',
        'Law/Treatment.lean: Law imports Merrillfront.Household.Spec, from Household, a higher layer',
    ]


def test_a_file_or_an_import_outside_the_layers_is_named(tmp_path):
    write(tmp_path, {
        'Ledger/Spec.lean': 'module\n',
        'Core/Shares/Spec.lean': 'module\n\npublic import Merrillfront.Tax.Spec\n',
    })
    assert violations(tmp_path) == [
        'Core/Shares/Spec.lean: imports Merrillfront.Tax.Spec, which is in no layer',
        'Ledger/Spec.lean: in no layer; move it under one of Core, Law, Household, Simulator',
    ]


def test_only_the_header_is_read():
    text = ('-- generated\nmodule\npublic import Aeneas\n\n/-!\nimport Merrillfront.Simulator.Death.Spec\n-/\n'
            'import Merrillfront.Simulator.Death.Spec\n')
    assert imports(text) == ['Aeneas']


def unbuilt(spec):
    """Find modules that the default Lake target would never check."""
    modules = {
        '.'.join(path.relative_to(spec.parent).with_suffix('').parts): path
        for path in spec.rglob('*.lean')
    }
    pending = imports(spec.with_suffix('.lean').read_text())
    while pending:
        path = modules.pop(pending.pop(), None)
        if path is not None:
            pending.extend(imports(path.read_text()))
    return sorted(modules)


def test_default_build_reaches_every_module():
    assert unbuilt(SPEC) == []


def test_a_module_missing_from_the_build_is_named(tmp_path):
    write(tmp_path, {
        'Merrillfront.lean': 'module\npublic import Merrillfront.Law.Return\n',
        'Merrillfront/Law/Return.lean': 'module\nimport Merrillfront.Core.Time\n',
        'Merrillfront/Core/Time.lean': 'module\n',
        'Merrillfront/Law/Example.lean': 'module\nimport Merrillfront.Law.Return\n',
    })
    assert unbuilt(tmp_path / 'Merrillfront') == ['Merrillfront.Law.Example']
