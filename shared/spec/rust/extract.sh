#!/bin/sh
# Regenerate ../Merrillfront/Extracted/Ledger.lean from src/lib.rs.
#
# Needs `charon` and `aeneas` built from the Aeneas commit pinned in
# ../lake-manifest.json. Prebuilt bundles: https://github.com/AeneasVerif/aeneas/releases
# Point AENEAS_HOME at the unpacked bundle (default: ~/.local/aeneas).
set -eu
cd "$(dirname "$0")"
tools="${AENEAS_HOME:-$HOME/.local/aeneas}"
"$tools/charon" cargo --preset=aeneas --dest-file=target/ledger.llbc
"$tools/aeneas" -backend lean target/ledger.llbc -dest ../Merrillfront/Extracted
