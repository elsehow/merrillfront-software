import json
from pathlib import Path
import pytest
from tools.migration.export import export, reviewed, sha


def review(root):
    (root/'app.py').write_text('print("invented demonstration")\n')
    return dict(schema_version=1,review_complete=True,files={'app.py':dict(
        sha256=sha((root/'app.py').read_bytes()),classification='software',
        review='Entire invented source inspected',provenance='Authored for this test',
        redistribution='Authored test source; no third-party content')})


def test_exact_review_excludes_history_and_unreviewed_private_neighbors(tmp_path):
    root=tmp_path/'source';root.mkdir(); manifest=review(root)
    (root/'.git').mkdir();(root/'.git/config').write_text('private history')
    (root/'.env').write_text('PRIVATE_TOKEN=not-an-actual-token')
    (root/'household.yaml').write_text('unreviewed private neighbor')
    path=tmp_path/'review.json';path.write_text(json.dumps(manifest))
    dest=tmp_path/'export';receipt=export(root,path,dest)
    assert sorted(p.name for p in dest.iterdir())==['app.py','export-receipt.json']
    assert receipt['git_history_included'] is False
    assert (dest/'app.py').read_bytes()==(root/'app.py').read_bytes()
    with pytest.raises(ValueError,match='new destination'): export(root,path,dest)


def test_changed_content_or_incomplete_review_never_exports(tmp_path):
    root=tmp_path/'source';root.mkdir();manifest=review(root)
    manifest['review_complete']=False
    with pytest.raises(ValueError,match='complete export review'): reviewed(root,manifest)
    manifest['review_complete']=True;(root/'app.py').write_text('changed')
    with pytest.raises(ValueError,match='changed'): reviewed(root,manifest)


@pytest.mark.parametrize('name',['../escape','.git/config','.env','.env.local','a/../app.py','link'])
def test_private_paths_and_symlinks_rejected(tmp_path,name):
    root=tmp_path/'source';root.mkdir();manifest=review(root)
    (root/'link').symlink_to(root/'app.py')
    manifest['files'][name]=manifest['files'].pop('app.py')
    with pytest.raises(ValueError): reviewed(root,manifest)
