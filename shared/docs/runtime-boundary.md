# Runtime and development boundary

Merrillfront owns financial state transitions, tax accounting, market sampling,
policy execution and scoring, behind the three programs in
[the interfaces](../../docs/interfaces.md). A caller keeps its household, broker
and configuration in its own repository and calls those programs.

## Separate locations

An installation contains software, native binaries and reviewed resources. A
caller's plan and its evidence live outside that installation, and so do any
writable jobs, caches and saved selections. Neither a missing plan nor a changed
working directory selects another checkout.

## Stable evaluations

Freeze the complete installation before preparing an evaluation: executables and
resource files. Preserve their identities alongside input and policy identities,
and leave them unchanged through publication and evaluation. A changed input,
policy or engine invalidates old publication. Archived studies remain unchanged;
moved files do not justify rewriting frozen manifests. Cache hits must reproduce
the modeled result while retaining truthful cache metadata.

## Development distribution

Only individually reviewed, hash-bound software, invented fixtures, permitted
public data and rewritten documentation enter a fresh repository. Existing Git
history, task history, household files, logs, results and credentials stay private.
Restricted datasets are always excluded. See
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
