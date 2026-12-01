#!/bin/bash
set -euo pipefail
tool_path=$(/bin/cat /home/mfdev/.local/merrillfront-tools/path.txt)
exec /usr/bin/systemd-run --quiet --collect --wait --pipe --service-type=exec \
 --uid=mfdev --gid=mfdev --slice=merrillfront-dev.slice \
 --property=RuntimeMaxSec=14400 --property=NoNewPrivileges=yes \
 --property=PrivateTmp=yes --property=ProtectSystem=strict \
 --property=ProtectHome=tmpfs --property=BindPaths=/home/mfdev \
 --property=ReadWritePaths=/home/mfdev --property=WorkingDirectory=/home/mfdev/merrillfront-software \
 --property=CapabilityBoundingSet= --property=RestrictSUIDSGID=yes \
 --property=LimitNOFILE=4096 --property=UMask=0077 \
 /usr/bin/env -i HOME=/home/mfdev USER=mfdev LOGNAME=mfdev LANG=C.UTF-8 \
 PATH="$tool_path" \
 CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0 RAYON_NUM_THREADS=2 RUST_TEST_THREADS=2 \
 /bin/bash "$@"
