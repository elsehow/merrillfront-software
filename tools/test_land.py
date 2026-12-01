"""Runs the real tools/land against real Git repositories.

The schedule test puts a pausing `git` first on PATH and releases the landers'
commands in the order of each model trace, so every interleaving the model
explores is also executed, and the repositories must end where the model says.
"""
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

import pytest

TOOLS = Path(__file__).resolve().parent
REPOSITORY = TOOLS.parent
spec = importlib.util.spec_from_file_location('land_model', TOOLS/'land_model.py')
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)

GIT = shutil.which('git')
NAMES = 'AB'
PAUSING_GIT = f'''#!/bin/sh
step=
case "$1 $2" in
    "fetch origin") step=fetch ;;
    "rebase origin/main") step=rebase ;;
    "push origin") step=push ;;
    "fetch .") step=fast_forward ;;
esac
case " $* " in *" merge --ff-only "*) step=fast_forward ;; esac
if [ -n "$step" ] && [ -n "$LAND_SCHEDULE" ]; then
    : > "$LAND_SCHEDULE/$LANDER.$step.waiting"
    while [ ! -e "$LAND_SCHEDULE/$LANDER.$step.go" ]; do sleep 0.005; done
fi
exec {GIT} "$@"
'''


def git(cwd, *arguments):
    return subprocess.run([GIT, '-C', str(cwd), '-c', 'user.name=Invented',
                           '-c', 'user.email=invented@example.invalid', *arguments],
                          check=True, capture_output=True, text=True).stdout.strip()


def commit(cwd, files, subject):
    for name, content in files.items():
        path = Path(cwd)/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
    git(cwd, 'add', '-A')
    git(cwd, 'commit', '-q', '-m', subject)


class Site:
    """An origin, a primary clone with main checked out, and one worktree per lander."""

    def __init__(self, root, script=None):
        self.root = root
        self.origin, self.primary = root/'origin.git', root/'primary'
        git(root, 'init', '-q', '--bare', '-b', 'main', str(self.origin))
        git(root, 'clone', '-q', str(self.origin), str(self.primary))
        git(self.primary, 'symbolic-ref', 'HEAD', 'refs/heads/main')
        commit(self.primary, {'README.md': '# Invented\n', 'shared/notes.md': 'invented\n', 'broker/README.md': '# Invented\n',
                              'tools/check.py': 'print("invented gate passed")\n'}, 'base')
        for name in ('tools/land', 'shared/tools/land', 'tools/publish_boundary.py'):
            target = self.primary/name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(script if script and name == 'shared/tools/land' else REPOSITORY/name, target)
        commit(self.primary, {}, 'tools')
        git(self.primary, 'push', '-q', 'origin', 'main')
        self.base = len(self.history(self.origin))

    def lander(self, name, files=None):
        worktree = self.root/f'lander-{name}'
        git(self.primary, 'worktree', 'add', '-q', '-b', f'land-{name}', str(worktree), 'main')
        commit(worktree, files or {f'shared/{name}.md': 'invented\n'}, name)
        return worktree

    def history(self, repository):
        return git(repository, 'log', '--reverse', '--format=%s', 'main').splitlines()

    def landed(self, repository):
        return tuple(NAMES.index(subject) for subject in self.history(repository)[self.base:])

    def status(self):
        return git(self.primary, 'status', '--porcelain', '--untracked-files=no')


def land(worktree, **environment):
    return subprocess.run(['sh', 'tools/land'], cwd=worktree, capture_output=True, text=True,
                          env={**os.environ, 'GIT_AUTHOR_NAME': 'Invented', 'GIT_COMMITTER_NAME': 'Invented',
                               'GIT_AUTHOR_EMAIL': 'invented@example.invalid',
                               'GIT_COMMITTER_EMAIL': 'invented@example.invalid', **environment})


@pytest.fixture
def site(tmp_path):
    return Site(tmp_path)


def test_a_landing_reaches_origin_and_a_clean_main_checkout_follows_it(site):
    """2026-06-12: the ref moved under the checkout, which then showed staged reverts."""
    result = land(site.lander('A'))
    assert result.returncode == 0, result.stderr
    assert site.landed(site.origin) == site.landed(site.primary) == (0,)
    assert site.status() == ''
    assert (site.primary/'shared/A.md').is_file()


def test_owner_edits_elsewhere_in_the_main_checkout_survive_the_landing(site):
    (site.primary/'README.md').write_text('# Owner edit in progress\n')
    result = land(site.lander('A'))
    assert result.returncode == 0, result.stderr
    assert site.landed(site.primary) == (0,)
    assert site.status() == 'M README.md'
    assert (site.primary/'README.md').read_text() == '# Owner edit in progress\n'


def test_owner_edits_to_a_landed_file_keep_local_main_where_it_was(site):
    (site.primary/'shared/notes.md').write_text('owner edit in progress\n')
    result = land(site.lander('A', {'shared/notes.md': 'landed\n'}))
    assert result.returncode == 0, result.stderr
    assert site.landed(site.origin) == (0,)
    assert site.landed(site.primary) == ()
    assert site.status() == 'M shared/notes.md'
    assert (site.primary/'shared/notes.md').read_text() == 'owner edit in progress\n'
    assert f'git -C {site.primary} merge --ff-only origin/main' in result.stderr


def test_commits_made_directly_on_local_main_are_kept_not_overwritten(site):
    """The "42-vs-47" divergence: the replaced script moved the ref and orphaned them."""
    lander = site.lander('A')
    commit(site.primary, {'shared/local.md': 'never pushed\n'}, 'local only')
    result = land(lander)
    assert result.returncode == 0, result.stderr
    assert site.landed(site.origin) == (0,)
    assert site.history(site.primary)[site.base:] == ['local only']
    assert site.status() == '' and 'local main did not move' in result.stderr


def test_local_main_follows_when_no_checkout_has_main(site):
    lander = site.lander('A')
    git(site.primary, 'checkout', '-q', '--detach')
    result = land(lander)
    assert result.returncode == 0, result.stderr
    assert site.landed(site.origin) == site.landed(site.primary) == (0,)


def test_landing_from_main_or_with_uncommitted_changes_is_refused(site):
    assert 'Switch to your feature branch' in land(site.primary).stderr
    lander = site.lander('A')
    (lander/'README.md').write_text('# uncommitted\n')
    assert 'commit or stash first' in land(lander).stderr
    assert site.landed(site.origin) == ()


def test_a_mixed_checkout_cannot_land_even_a_markdown_only_change(site):
    lander = site.lander('A')
    (lander/'transactions-20260101000000.csv').write_text('invented\n')
    result = land(lander, LAND_SKIP_TESTS='1')
    assert result.returncode != 0
    assert 'publish boundary: transactions-20260101000000.csv' in result.stderr
    assert site.landed(site.origin) == ()


def test_skipping_the_gates_is_refused_for_anything_but_markdown(site):
    result = land(site.lander('A', {'shared/tools/tool.py': 'print("invented")\n'}), LAND_SKIP_TESTS='1')
    assert result.returncode != 0
    assert 'restricted to Markdown-only changes' in result.stderr
    assert site.landed(site.origin) == ()


def test_a_failing_gate_stops_the_landing_before_the_push(site):
    result = land(site.lander('A', {'tools/check.py': 'raise SystemExit("invented failure")\n'}))
    assert result.returncode != 0
    assert site.landed(site.origin) == ()


def run_schedule(site, schedule, tmp_path):
    shim, control = tmp_path/'shim', tmp_path/'control'
    shim.mkdir()
    control.mkdir()
    (shim/'git').write_text(PAUSING_GIT)
    (shim/'git').chmod(0o755)
    path = str(shim) + os.pathsep + os.environ['PATH']
    worktrees = [site.lander(name) for name in NAMES]
    processes = [subprocess.Popen(['sh', 'tools/land'], cwd=worktree, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL,
                                  env={**os.environ, 'PATH': path, 'LAND_SCHEDULE': str(control), 'LANDER': name,
                                       'GIT_AUTHOR_NAME': 'Invented', 'GIT_COMMITTER_NAME': 'Invented',
                                       'GIT_AUTHOR_EMAIL': 'invented@example.invalid',
                                       'GIT_COMMITTER_EMAIL': 'invented@example.invalid'})
                 for name, worktree in zip(NAMES, worktrees)]

    def wait_for(condition):
        deadline = time.monotonic() + 30
        while not condition():
            assert time.monotonic() < deadline, f'schedule {schedule} stalled'
            time.sleep(0.005)

    try:
        for position, (index, step) in enumerate(schedule):
            name = NAMES[index]
            wait_for(lambda: (control/f'{name}.{step}.waiting').exists())
            (control/f'{name}.{step}.go').touch()
            later = [next_step for other, next_step in schedule[position + 1:] if other == index]
            if later:
                wait_for(lambda: (control/f'{name}.{later[0]}.waiting').exists())
            else:
                processes[index].wait(timeout=30)
    finally:
        for process in processes:
            process.kill()
            process.wait()
    return [process.returncode != 0 for process in processes]


def test_every_modelled_schedule_of_two_landers_ends_where_the_model_says(tmp_path):
    schedules = list(model.schedules(model.FAST_FORWARD, 2))
    assert len(schedules) > 50
    for number, (schedule, expected) in enumerate(schedules):
        root = tmp_path/str(number)
        root.mkdir()
        site = Site(root)
        rejected = run_schedule(site, schedule, root)
        assert rejected == [lander.rejected for lander in expected.landers], schedule
        assert site.landed(site.origin) == expected.origin, schedule
        assert site.landed(site.primary) == expected.main, schedule
        assert site.status() == '', schedule
