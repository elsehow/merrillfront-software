import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
import pytest
from .source_bundle import bundle, restricted
from .synthetic_benchmark import run


def test_bundle_requires_review_and_excludes_restricted_inputs(tmp_path):
    import hashlib
    import tarfile
    source = tmp_path/'source'; source.mkdir()
    (source/'code.py').write_text('print("invented")\n')
    (source/'unreviewed-report.csv').write_text('must stay local\n')
    entry = dict(sha256=hashlib.sha256((source/'code.py').read_bytes()).hexdigest(),
                 classification='software', review='independent example reviewed',
                 provenance='authored for this test', redistribution='test author permits')
    manifest = dict(schema_version=1, review_complete=True, files={'code.py': entry})
    review = tmp_path/'review.json'; review.write_text(json.dumps(manifest))
    output = tmp_path/'bundle.tar.gz'
    bundle(output, review, source)
    with tarfile.open(output) as archive:
        assert set(archive.getnames()) == {'code.py', 'export-receipt.json'}
    with pytest.raises(ValueError, match='must be new'):
        bundle(output, review, source)
    for name in ('data/vendor/gfd/example.csv', 'data/calibration/snapshot.toml',
                 'crates/market/data/historical_monthly_returns/example.csv',
                 'crates/home-cost/data/source.csv',
                 'crates/sim/data/disability/termination.toml'):
        assert restricted(name)
        path = source/name; path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((source/'code.py').read_bytes())
        manifest['files'] = {name: entry}
        review.write_text(json.dumps(manifest))
        with pytest.raises(ValueError, match='Restricted datasets'):
            bundle(tmp_path/'rejected.tar.gz', review, source)
        assert not (tmp_path/'rejected.tar.gz').exists()
    manifest['files'] = {'code.py': entry}; manifest['review_complete'] = False
    review.write_text(json.dumps(manifest))
    with pytest.raises(ValueError, match='complete export review'):
        bundle(tmp_path/'unreviewed.tar.gz', review, source)


def test_resume_verifies_artifacts_and_rejects_changed_design(tmp_path):
    engine=tmp_path/'fake-engine'
    engine.write_text('''#!/usr/bin/env python3
import json,sys
from pathlib import Path
a=sys.argv
seeds=json.loads(Path(a[a.index('--trial')+1]).read_text())['seeds']
for _ in range(3): print(json.dumps({'per_path':[{'seed':s,'value':1} for s in seeds]}))
''')
    engine.chmod(0o700)
    out=tmp_path/'results'
    run(engine,out,[2],[1,2])
    assert json.loads((out/'summary.json').read_text())['worker_parity']
    run(engine,out,[2],[1,2])
    with pytest.raises(ValueError,match='identity changed'):
        run(engine,out,[3],[1,2])
    (out/'2p-1w/score.jsonl').write_text('changed')
    with pytest.raises(ValueError,match='artifact changed'):
        run(engine,out,[2],[1,2])


def test_concurrent_run_is_rejected_before_launch(tmp_path):
    with (tmp_path/'.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with pytest.raises(ValueError,match='already running'):
            run(tmp_path/'missing-engine',tmp_path,[2],[1])


def test_cancel_stops_child_and_incomplete_job_can_resume(tmp_path):
    engine = tmp_path/'engine'
    engine.write_text('''#!/usr/bin/env python3
import json,os,sys,time
from pathlib import Path
marker=Path(__file__).with_suffix('.started')
if not marker.exists():
    marker.write_text(str(os.getpid()))
    time.sleep(30)
seeds=json.loads(Path(sys.argv[sys.argv.index('--trial')+1]).read_text())['seeds']
for _ in range(3): print(json.dumps({'per_path':[{'seed':s,'value':1} for s in seeds]}))
''')
    engine.chmod(0o700)
    output=tmp_path/'results'
    child=subprocess.Popen([sys.executable,str(Path(__file__).with_name('synthetic_benchmark.py')),
        '--binary',str(engine),'--output',str(output),'--paths','2','--workers','1'],
        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    try:
        deadline=time.monotonic()+5
        while not engine.with_suffix('.started').exists() and time.monotonic()<deadline:
            time.sleep(.02)
        assert engine.with_suffix('.started').exists()
        pid=int(engine.with_suffix('.started').read_text())
        child.send_signal(signal.SIGTERM)
        assert child.wait(timeout=5)!=0
        with pytest.raises(ProcessLookupError):
            os.kill(pid,0)
        assert not (output/'summary.json').exists()
        run(engine,output,[2],[1])
        assert json.loads((output/'summary.json').read_text())['complete']
    finally:
        if child.poll() is None:
            child.terminate()
            child.wait(timeout=5)
