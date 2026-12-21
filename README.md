# Merrillfront software

Reviewed software for private, non-commercial development with invented data.
The native engine is in `shared/`. [The interfaces](docs/interfaces.md) are the
three programs a caller may use (tax, rebalancer and forecaster); everything else
is internal. Broker adapters and household workflow live with their callers.

The imported source has an exact per-component `export-receipt.json`. Those
receipts describe the initial import, not arbitrary later commits. New releases
require a new review/export receipt for the selected source revision.

No household inputs, broker reports, original Git/task history, licensed market
data, historical output or credentials belong here. Original private repositories
and evidence remain separate. The source review does not certify the financial
model or authorize private deployment. Component migration notes describe work
still requiring operational acceptance.

## Development

### Rebalancing inputs

The benchmark target is an input to the rebalancer. VT is the current default
and worked example, not a hard-coded requirement or a required portfolio holding.
Select `target_fund` and supply its dated holdings in the pinned composition
bundle, alongside composition data for the funds being evaluated. A missing
benchmark composition is rejected; selecting a ticker alone does not supply its
weights. The allocation and `target_basis` specify which sleeve and exposure basis
to match. See the [rebalancer API and input pipeline](shared/docs/rebalance-api-and-warnings.md)
and [composition policy configuration](shared/docs/composition-optimizer.md).

### Setup and checks

Use the pinned Rust toolchain in `shared/` (`tools/bootstrap_linux.sh` installs
it). Install elan for the pinned Lean toolchain and fetch the Mathlib cache once
as described in [the spec](shared/spec/README.md).

```sh
python3 tools/check.py
```

The check command builds a dependency-free Rust runner with pinned Cargo. The
runner uses locked, offline Cargo builds with the local dependency cache. It
reports every failing stage in one run. You can also launch it directly
from the repository root after building it:

```sh
(cd shared && cargo build --locked --offline --manifest-path ../tools/workspace-check/Cargo.toml --target-dir target/workspace-check)
shared/target/workspace-check/debug/mf-workspace-check --root "$PWD"
```

Work on a feature branch. Commit reviewed changes, then run `tools/land` to
rebase on the latest main, run the gates, and fast-forward push.
Landing software does not select or activate a private release.

All checks use independently generated market observations and invented
households. Read `shared/README.md` for the synthetic build, and
`shared/docs/runtime-boundary.md` for input/state separation. Synthetic results
exercise implementation and are not investment forecasts.

Builds and tests must run in a development environment with no private mounts,
forwarded SSH agent, provider credentials or household-connected applications.
A new remote agent session must not inherit the household-bearing conversation.

## Private releases

Development commits do not activate private software.

This repository's history was restarted on 2026-12-01 from the reviewed main tree.
Original import manifests remain provenance records for the original import, whose
history is kept privately. They are not inventories of this or later revisions.
