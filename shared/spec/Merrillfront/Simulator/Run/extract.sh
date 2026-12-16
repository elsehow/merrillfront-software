#!/bin/sh
# Translate the production monthly driver using the pinned Aeneas tool bundle.
set -eu
cd "$(dirname "$0")/../../../.."
tools="${AENEAS_HOME:-$HOME/.local/aeneas}"
source=crates/sim/src/runner/monthly.rs
dest=spec/Merrillfront/Simulator/Run
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

"$tools/charon" rustc --preset=aeneas --sysroot default \
    --start-from monthly::step_turn --start-from monthly::advance \
    --dest-file "$tmp/monthly.llbc" -- --crate-type lib --edition 2024 "$source"
"$tools/aeneas" -backend lean -abort-on-error "$tmp/monthly.llbc" -dest "$tmp"
mv "$tmp/Monthly.lean" "$dest/Monthly.lean"
{
    echo '# SHA-256 of the production monthly driver and its Aeneas translation.'
    for file in "$source" "$dest/Monthly.lean"; do
        echo "\"$file\" = \"$(sha256sum "$file" | cut -d ' ' -f 1)\""
    done
} > "$dest/Monthly.sha256.toml"
