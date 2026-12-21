#!/bin/sh
# Install pinned developer tools as an unprivileged user on a clean Linux VM.
set -eu

fail() {
    printf '%s\n' "$*" >&2
    exit 1
}

machine=$(uname -m)
if [ "$(id -u)" -eq 0 ] || [ "$(uname -s)" != Linux ]; then
    fail 'Use an unprivileged Linux x86_64/aarch64 development account'
fi
case "$machine" in
    x86_64)
        rustup_digest=20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c
        ;;
    aarch64)
        rustup_digest=e3853c5a252fca15252d07cb23a1bdd9377a8c6f3efa01531109281ae47f841c
        ;;
    *) fail 'Use an unprivileged Linux x86_64/aarch64 development account' ;;
esac
if [ -n "${SSH_AUTH_SOCK:-}${GITHUB_TOKEN:-}${GH_TOKEN:-}${AWS_SECRET_ACCESS_KEY:-}" ]; then
    fail 'Do not bootstrap with forwarded agents or provider credentials'
fi

tool_root="$HOME/.local/merrillfront-tools"
mkdir -p "$HOME/.local"
mkdir "$tool_root" || fail 'Tool directory already exists or could not be created'
temporary=$(mktemp -d "${TMPDIR:-/tmp}/merrillfront-bootstrap-XXXXXXXX")
trap 'rm -rf -- "$temporary"' EXIT
trap 'exit 1' HUP INT TERM

download() {
    url=$1
    destination=$2
    checksum=$3
    curl --disable --fail --location --proto '=https' --proto-redir '=https' \
        --max-time 60 --silent --show-error --output "$destination" -- "$url"
    actual=$(sha256sum < "$destination")
    if [ "${actual%% *}" != "$checksum" ]; then
        fail "Official dependency checksum differs: ${destination##*/}"
    fi
}

tool_environment() {
    env -i "HOME=$HOME" "PATH=$tool_path" "LANG=${LANG:-C}" "TERM=${TERM:-dumb}" \
        CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0 RAYON_NUM_THREADS=2 RUST_TEST_THREADS=2 \
        "$@"
}

rustup="$temporary/rustup-init"
download "https://static.rust-lang.org/rustup/archive/1.28.2/$machine-unknown-linux-gnu/rustup-init" "$rustup" "$rustup_digest"
chmod 700 "$rustup"
tool_path="${PATH:-/usr/bin:/bin}"
tool_environment "$rustup" -y --no-modify-path --profile minimal --default-toolchain 1.95 --component rustfmt,clippy
tool_path="$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"

printf '%s\n' "$tool_path" > "$tool_root/path.txt"
printf 'Tools installed; PATH is recorded in %s\n' "$tool_root/path.txt"
echo 'No checks, simulations, repository pushes or release changes were made.'
