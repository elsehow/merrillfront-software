"""Persistent local worker for explicit joint recommendation requests.

An inherited file lock proves the worker is attached, including slow process
startup. Status never starts a calculation, infers death from elapsed time, or
relaunches an interrupted job. Native inputs/results remain in private caches.
"""
from datetime import datetime, timezone
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys

from . import allocation, native_coordinator as coordinator
from .identity import digest
from tools.comparison.contract import seal
from tools.comparison.study import read_sealed, write

TERMINAL = {'published','unsupported','failed'}


def base(plan):
    return allocation.root(plan)/'native-workers'


def directory(plan, job):
    if not isinstance(job,str) or len(job)!=64 or any(c not in '0123456789abcdef' for c in job):
        raise ValueError('A native worker job identity is required')
    return base(plan)/job


def attached(folder):
    with (folder/'worker.lock').open('r+') as lease:
        try:
            fcntl.flock(lease,fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
    return False


def request_at(folder):
    value=read_sealed(folder/'request.json')
    body={k:v for k,v in value.items() if k!='content_sha256'}
    if (set(body)!={'kind','schema_version','context_id','selection_id','configuration'}
            or value.get('kind')!='native_recommendation_job' or value['schema_version']!=1
            or digest(body)!=folder.name):
        raise ValueError('Native worker request changed')
    return value


def status(plan, job=None):
    """Read-only status: no broker call, source refresh, calculation or retry."""
    if job is None:
        pointer=base(plan)/'current.json'
        if not pointer.exists():
            return dict(kind='native_recommendation_job_status',schema_version=1,phase='idle',active=False,
                        recommendation_eligible=False,execution_authority=False)
        job=json.loads(pointer.read_text())['job_id']
    folder=directory(plan,job)
    request=request_at(folder)
    path=folder/'status.json'
    progress=read_sealed(path) if path.exists() else dict(phase='queued')
    active=attached(folder)
    if not active and progress['phase'] not in TERMINAL:
        progress=dict(progress,phase='interrupted',
            error='The worker is no longer attached. Inspect the retained attempt before starting another calculation.')
    return dict(kind='native_recommendation_job_status',schema_version=1,job_id=job,
        context_id=request['context_id'],selection_id=request['selection_id'],
        **{k:v for k,v in progress.items() if k!='content_sha256'},active=active,
        recommendation_eligible=False,execution_authority=False)


def progress(folder,phase,**details):
    allocation.atomic(folder/'status.json',seal(dict(phase=phase,
        updated_at=datetime.now(timezone.utc).isoformat(),**details)))


def spawn(plan,job,lease,log):
    return subprocess.Popen([sys.executable,'-m','tools.trades.native_worker',
        str(Path(plan).resolve()),job,str(lease.fileno())],cwd=allocation.ROOT,
        stdin=subprocess.DEVNULL,stdout=log,stderr=log,pass_fds=(lease.fileno(),),
        start_new_session=True,env={**os.environ,
            'RAYON_NUM_THREADS':os.environ.get('RAYON_NUM_THREADS',str(min(6,os.cpu_count() or 1))),
            'MERRILLFRONT_WORKERS':os.environ.get('MERRILLFRONT_WORKERS','1')})


def start(plan,context_id,selection_id):
    """One explicit request starts preparation then, if supported, calculation."""
    coordinator.require_current(plan,context_id,selection_id)
    config=coordinator.configuration()
    request=dict(kind='native_recommendation_job',schema_version=1,
                 context_id=context_id,selection_id=selection_id,configuration=config)
    job=digest(request)
    root=base(plan);root.mkdir(parents=True,exist_ok=True,mode=0o700)
    with (root/'launch.lock').open('a') as launch:
        fcntl.flock(launch,fcntl.LOCK_EX)
        previous=status(plan)
        if previous.get('job_id')==job:
            return previous  # Repeated clicks/status recovery never restart.
        if previous['active'] or previous['phase']=='interrupted':
            raise ValueError('A previous native calculation is still attached or needs inspection')
        folder=directory(plan,job)
        if folder.exists():
            return status(plan,job)
        folder.mkdir(mode=0o700)
        write(folder/'request.json',seal(request))
        with (folder/'worker.lock').open('a') as lease:
            fcntl.flock(lease,fcntl.LOCK_EX | fcntl.LOCK_NB)
            progress(folder,'queued')
            # The child inherits this same open file description. Closing the
            # parent's descriptor leaves its lock held; LOCK_UN would not.
            child=None
            try:
                fd=os.open(folder/'worker.log',os.O_WRONLY | os.O_CREAT | os.O_EXCL,0o600)
                with os.fdopen(fd,'w') as log:
                    child=spawn(plan,job,lease,log)
                write(folder/'launch.json',dict(pid=child.pid,job_id=job))
            except Exception as error:
                if child is None:
                    progress(folder,'failed',error=str(error))
                raise
            finally:
                allocation.atomic(root/'current.json',dict(job_id=job))
        return status(plan,job)


def work(plan,job,lease_fd):
    folder=directory(plan,job)
    lease=os.fdopen(lease_fd,'a')
    with lease:
        expected=os.stat(folder/'worker.lock')
        actual=os.fstat(lease.fileno())
        if (actual.st_dev,actual.st_ino)!=(expected.st_dev,expected.st_ino):
            raise ValueError('Worker did not inherit its declared lease')
        fcntl.flock(lease,fcntl.LOCK_EX | fcntl.LOCK_NB)
        try:
            request=request_at(folder)
            if coordinator.configuration()!=request['configuration']:
                raise ValueError('Native worker configuration changed before preparation')
            progress(folder,'preparing')
            prepared=coordinator.prepare(plan,request['context_id'],request['selection_id'])
            if prepared['configuration']!=request['configuration']:
                raise ValueError('Preparation differs from the requested native model')
            if not prepared['ready']:
                progress(folder,'unsupported',attempt_id=prepared['attempt_id'],blockers=prepared['blockers'])
                return
            progress(folder,'running',attempt_id=prepared['attempt_id'],
                     maximum_path_evaluations=prepared['maximum_path_evaluations'])
            publication=coordinator.run(plan,prepared['attempt_id'])
            progress(folder,'published',attempt_id=prepared['attempt_id'],
                     publication_id=publication['content_sha256'])
        except Exception as error:
            progress(folder,'failed',error=str(error))
            raise


if __name__=='__main__':
    work(Path(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
