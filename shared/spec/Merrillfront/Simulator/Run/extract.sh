#!/bin/sh
# Translate the production monthly driver and scheduled account adapter with the pinned Aeneas tools.
set -eu
cd "$(dirname "$0")/../../../.."
tools="${AENEAS_HOME:-$HOME/.local/aeneas}"
source=crates/sim/src/runner/monthly.rs
dest=spec/Merrillfront/Simulator/Run
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

"$tools/charon" rustc --preset=aeneas --sysroot default \
    --start-from monthly::step_turn --start-from monthly::advance \
    --start-from monthly::scheduled::run \
    --dest-file "$tmp/monthly.llbc" -- --crate-type lib --edition 2024 -A dead_code "$source"
"$tools/aeneas" -backend lean -abort-on-error "$tmp/monthly.llbc" -dest "$tmp"
sed 's/[[:blank:]]*$//' "$tmp/Monthly.lean" > "$dest/Monthly.lean"
{
    echo '# SHA-256 of the monthly driver, account adapter and their Aeneas translations.'
    for file in "$source" crates/sim/src/runner/accounts.rs \
        crates/sim/src/runner/accounts/turn.rs \
        crates/sim/src/account_ledger.rs crates/sim/src/account_ledger/holdings.rs \
        crates/sim/src/account_ledger/month.rs crates/sim/src/account_ledger/rule_settings.rs \
        "$dest/Monthly.lean"; do
        echo "\"$file\" = \"$(sha256sum "$file" | cut -d ' ' -f 1)\""
    done
} > "$dest/Monthly.sha256.toml"
