# Local private migration archives

Run these commands only on an authorized private host. Capture includes ignored
files and Git history. Keep the archive outside the checkout and store it as
private evidence. The archive is neither a reviewed software export nor an
off-device backup.

```sh
mf-install archive capture SOURCE DESTINATION
mf-install archive verify DESTINATION
mf-install archive restore DESTINATION TARGET
mf-install archive restore DESTINATION TARGET --member relative/path
```

These commands replace `tools/migration/baseline.py`. Existing schema version 1
archives work with `verify` and `restore` directly. Capture and restore publish
only to new directories. Repeat `--member` to restore multiple exact manifest
paths. Restore preserves file modes and symlink targets, skips runtime sockets,
and can recreate symlinks pointing outside the restored directory. The restore
count includes the files and symlinks it creates. Archive paths and symlink
targets use UTF-8. Verification checks archived bytes against the manifest.
Retain the original manifest as the record of the capture.
