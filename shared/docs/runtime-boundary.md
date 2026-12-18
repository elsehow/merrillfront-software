# Runtime and development boundary

Merrillfront owns financial state transitions, tax accounting, market sampling,
policy execution and scoring. The broker adapter creates executable proposals
and consumes the same installed engine and input identities. Planning,
evaluation, and trade commands share that policy and accounting machinery.

## Separate locations

An installation contains software, native binaries, Python dependencies,
and reviewed resources. A selected plan and its evidence live outside
that installation. Writable jobs, caches and saved selections have a separate
state directory. Connector credentials have a separate, explicitly selected file.
Neither a missing plan nor a changed working directory selects another checkout.

`tools/runtime_launch.py` reads a versioned runtime JSON file. It validates the
locations without starting a service. Relative plan references retain their
plan-relative meaning. Broker consumers receive the same plan, compatible shared
modules and native tax binary.

Demo mode strips inherited credentials and refuses live broker transport. Its
broker adapter calls production read/proposal handlers on invented observations.
It has no order-execution route. Runtime validation requires independently generated
market, housing and disability-termination data profiles. This process-level
configuration is supplemented by operating-system file and network restrictions.

The private coordinator in `tools/broker.py` can still call an explicitly
configured loopback service via `MERRILLFRONT_BROKER_URL`. This package supplies
no HTTP server. The broker CLI runs directly, and the offline adapter accepts
only demo requests.

## Stable evaluations

Freeze the complete installation before preparing an evaluation: executable,
coordinator source, resource files and dependency environments. Preserve its
identities alongside input and policy identities. Leave it unchanged through
publication and evaluation. Rebuilding only the executable, or copying it
while editing coordinator modules, does not freeze an installation.

A changed input, policy or engine invalidates old publication. Archived studies
remain unchanged; moved files do not justify rewriting frozen manifests. Cache
hits must reproduce the modeled result while retaining truthful cache metadata.

## Development distribution

Only individually reviewed, hash-bound software, invented fixtures, permitted
public data and rewritten documentation enter a fresh repository. Existing Git
history, task history, household files, logs, results and credentials stay private.
Use `mf-install export --source TREE --review REVIEW` to validate the allowlist.
Add `--destination NEW_DIR` to copy it. The benchmark command
`mf-install bundle --source TREE --review REVIEW OUTPUT.tar.gz` uses that same
exporter with GNU tar. Restricted datasets are always excluded. See
`data/NOTICE.txt` for source and data-profile distinctions.

A remote development agent needs a separate execution environment and scoped
repository credentials. It must not receive private mounts, forwarded agents,
private-service tunnels, household-connected apps or household-bearing chat
history. Running SSH commands from an agent that can read private files does not
provide that separation.

## Promotion

Development changes do not activate a private installation. The private side
selects a reviewed, platform-compatible release, validates its input and consumer
contracts, and preserves a compatible state/input snapshot before switching.
Rollback retains the previous installation and evidence. Private outputs and
unrestricted logs are not developer artifacts. End-to-end promotion, rollback,
remote confinement and fresh rebuild remain migration acceptance requirements.
