#!/bin/sh
# Translate the production monthly driver and account phases with the pinned Aeneas tools.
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

source=crates/sim/src/runner/accounts/settlement.rs
adapter=crates/sim/src/runner/accounts.rs
"$tools/charon" rustc --preset=aeneas --sysroot default \
    --start-from settlement::review --start-from settlement::settle --start-from settlement::close \
    --dest-file "$tmp/settlement.llbc" -- --crate-type lib --edition 2024 -A dead_code "$source"
"$tools/aeneas" -backend lean -abort-on-error "$tmp/settlement.llbc" -dest "$tmp"
mv "$tmp/Settlement.lean" "$dest/Settlement.lean"
{
    echo '# SHA-256 of the scheduled account phases, adapter wiring and Aeneas translation.'
    for file in "$source" "$adapter" "$dest/Settlement.lean"; do
        echo "\"$file\" = \"$(sha256sum "$file" | cut -d ' ' -f 1)\""
    done
} > "$dest/Settlement.sha256.toml"
