"""Real detached-process/lock tests with synthetic work; no native MC or broker."""
from copy import deepcopy
import subprocess
import sys
import time

import pytest

from . import allocation, native_worker as w


CHILD = '''
import json,sys,time
from pathlib import Path
from tools.trades import allocation,native_worker as w
root=Path(sys.argv[1]);job=sys.argv[2];fd=int(sys.argv[3]);mode=sys.argv[4]
allocation.root=lambda _:root
config={"synthetic":True}
w.coordinator.configuration=lambda:config
def prepare(*args):
    deadline=time.monotonic()+30
    while not (root/'release').exists():
        if time.monotonic()>deadline: raise RuntimeError('fixture release timed out')
        time.sleep(.01)
    if mode=='fail': raise ValueError('synthetic preparation failure')
    return dict(configuration=config,ready=mode!='unsupported',attempt_id='prepared',
                blockers=['unsupported fixture'] if mode=='unsupported' else [],maximum_path_evaluations={"total":2})
w.coordinator.prepare=prepare
def run(*args):
    (root/'ran').write_text('synthetic calculation only')
    return dict(content_sha256='synthetic-publication')
w.coordinator.run=run
w.work('plan',job,fd)
'''


@pytest.fixture
def worker(tmp_path,monkeypatch):
    root=tmp_path/'plan';root.mkdir()
    config={'synthetic':True}
    monkeypatch.setattr(allocation,'root',lambda _:root)
    monkeypatch.setattr(w.coordinator,'require_current',lambda *a:None)
    monkeypatch.setattr(w.coordinator,'configuration',lambda:deepcopy(config))
    processes=[]
    mode={'value':'success'}
    def spawn(plan,job,lease,log):
        proc=subprocess.Popen([sys.executable,'-c',CHILD,str(root),job,str(lease.fileno()),mode['value']],
            cwd=allocation.ROOT,stdin=subprocess.DEVNULL,stdout=log,stderr=log,
            pass_fds=(lease.fileno(),),start_new_session=True)
        processes.append(proc)
        return proc
    monkeypatch.setattr(w,'spawn',spawn)
    yield root,config,mode,processes
    for process in processes:
        if process.poll() is None:process.terminate()
        process.wait(timeout=10)


def wait_for(predicate):
    deadline=time.monotonic()+15
    while time.monotonic()<deadline:
        value=predicate()
        if value:return value
        time.sleep(.01)
    raise AssertionError('Synthetic worker did not reach its expected state')


def test_detached_worker_retains_lease_and_repeated_clicks_never_spawn_again(worker):
    root,_,_,processes=worker
    first=w.start('plan','context','selection')
    assert first['active'] is True and first['phase'] in ('queued','preparing')
    assert len(processes)==1
    assert w.start('plan','context','selection')['job_id']==first['job_id']
    assert len(processes)==1
    assert w.status('plan',first['job_id'])['active'] is True
    (root/'release').touch()
    processes[0].wait(timeout=15)
    assert processes[0].returncode==0
    done=w.status('plan')
    assert done['phase']=='published' and done['active'] is False
    assert done['publication_id']=='synthetic-publication'
    assert done['recommendation_eligible'] is False and done['execution_authority'] is False
    assert w.start('plan','context','selection')==done
    assert len(processes)==1 and (root/'ran').exists()


def test_status_never_needs_current_broker_or_starts_a_calculation(worker,monkeypatch):
    _,_,_,processes=worker
    assert w.status('plan')['phase']=='idle'
    w.start('plan','context','selection')
    monkeypatch.setattr(allocation,'context',lambda *a:pytest.fail('Status contacted the broker'))
    value=allocation.execute('plan',dict(action='native-search-status'))
    assert value['active'] is True and len(processes)==1


def test_killed_worker_is_interrupted_without_restart_or_world_reuse(worker):
    _,config,_,processes=worker
    first=w.start('plan','context','selection')
    wait_for(lambda:w.status('plan')['phase']=='preparing')
    processes[0].terminate();processes[0].wait(timeout=10)
    interrupted=w.status('plan')
    assert interrupted['phase']=='interrupted' and interrupted['active'] is False
    assert w.start('plan','context','selection')==interrupted
    config['changed']=True
    with pytest.raises(ValueError,match='needs inspection'):
        w.start('plan','context','new-selection')
    assert len(processes)==1 and first['job_id']==interrupted['job_id']


@pytest.mark.parametrize('mode,phase',[('unsupported','unsupported'),('fail','failed')])
def test_preparation_failure_or_unsupported_model_never_runs(worker,mode,phase):
    root,_,choice,processes=worker
    choice['value']=mode
    (root/'release').touch()
    w.start('plan','context','selection')
    processes[0].wait(timeout=15)
    value=w.status('plan')
    assert value['phase']==phase and value['active'] is False
    assert not (root/'ran').exists()
    assert w.start('plan','context','selection')==value and len(processes)==1


def test_new_selection_cannot_launch_a_second_live_worker(worker):
    _,_,_,processes=worker
    w.start('plan','context','selection')
    with pytest.raises(ValueError,match='still attached'):
        w.start('plan','context','different-selection')
    assert len(processes)==1


def test_spawn_failure_is_retained_and_not_retried(worker,monkeypatch):
    def failed(*args):raise OSError('synthetic spawn failure')
    monkeypatch.setattr(w,'spawn',failed)
    with pytest.raises(OSError,match='spawn failure'):
        w.start('plan','context','selection')
    value=w.status('plan')
    assert value['phase']=='failed' and value['active'] is False
    assert w.start('plan','context','selection')==value


def test_worker_requests_cannot_address_other_files(worker):
    with pytest.raises(ValueError,match='job identity'):
        w.status('plan','../request.json')


def test_real_launcher_detaches_and_passes_only_its_lease(tmp_path,monkeypatch):
    captured={}
    def popen(args,**kwargs):captured.update(args=args,**kwargs)
    monkeypatch.setattr(subprocess,'Popen',popen)
    with (tmp_path/'lease').open('a') as lease,(tmp_path/'log').open('w') as log:
        # This invokes the real launcher (the fixture above replaces it only
        # to substitute a synthetic coordinator inside the actual child).
        w.spawn('plan','a'*64,lease,log)
        assert captured['start_new_session'] is True
        assert captured['pass_fds']==(lease.fileno(),)
        assert captured['stdin']==subprocess.DEVNULL
        assert captured['stdout'] is log and captured['stderr'] is log
        assert captured['args'][1:3]==['-m','tools.trades.native_worker']
