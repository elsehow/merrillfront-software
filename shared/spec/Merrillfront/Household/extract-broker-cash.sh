#!/bin/sh
# Translate the cash reconciliation used by the production broker verifier.
set -eu
cd "$(dirname "$0")/../../.."
tools="${AENEAS_HOME:-$HOME/.local/aeneas}"
source=crates/rebalance/src/verify/cash.rs
dest=spec/Merrillfront/Household
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

"$tools/charon" rustc --preset=aeneas --sysroot default \
    --start-from broker_cash::reconciles --start-from broker_cash::keeps_reserve \
    --start-from broker_cash::plan --dest-file "$tmp/broker_cash.llbc" \
    -- --crate-name broker_cash --crate-type lib --edition 2024 "$source"
"$tools/aeneas" -backend lean -abort-on-error "$tmp/broker_cash.llbc" -dest "$tmp"
mv "$tmp/BrokerCash.lean" "$dest/BrokerCash.lean"
{
    echo '# SHA-256 of the broker cash check and its Aeneas translation.'
    for file in "$source" "$dest/BrokerCash.lean"; do
        echo "\"$file\" = \"$(sha256sum "$file" | cut -d ' ' -f 1)\""
    done
} > "$dest/BrokerCash.sha256.toml"
