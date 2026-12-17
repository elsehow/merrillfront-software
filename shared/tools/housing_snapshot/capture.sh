#!/bin/sh
set -eu

tool=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
shared=$(CDPATH= cd -- "$tool/../.." && pwd)
record="${HOME:-}/.local/merrillfront-tools/path.txt"
if [ -n "${HOME:-}" ] && [ -f "$record" ]; then
    PATH="$(cat "$record"):${PATH:-/usr/bin:/bin}"
    export PATH
fi

cd "$shared"
binary="$shared/target/workspace-check/debug/mf-capture-housing"
# Only the native operator needs the credential. Do not pass it to Cargo.
(unset HOUSKI_API_KEY
 cargo build --locked --offline --quiet --manifest-path "$tool/Cargo.toml" --target-dir "$shared/target/workspace-check")
exec "$binary" "$@"
