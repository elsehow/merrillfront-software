# Merrillfront software

Reviewed software for private, non-commercial development with invented data.
The shared native engine is in `shared/`; the executable broker adapter is in
`broker/`. Both belong to this repository so a release binds compatible versions.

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

Use the pinned Rust, Python and Node versions in `shared/`. Install each Python
lock and frontend lock separately:

```sh
uv sync --locked --project shared
uv sync --locked --project broker
npm --prefix shared/web ci
npm --prefix broker ci
python3 tools/check.py
```

Work on a feature branch. Commit reviewed changes, then run `tools/land` to
rebase on the latest main, run both components’ gates, and fast-forward push.
Landing software does not select or activate a private release.

All checks use independently generated market/housing observations and invented
households. Read `shared/README.md` for the bounded native demo, and
`shared/docs/runtime-boundary.md` for input/state separation. Synthetic results
exercise implementation and are not investment forecasts.

Builds and previews must run in a development environment with no private mounts,
forwarded SSH agent, provider credentials or household-connected applications.
A new remote agent session must not inherit the household-bearing conversation.
Keep preview listeners on loopback and use a user-controlled SSH tunnel.

## Private releases

`shared/tools/migration/package.py` builds both components for the destination
platform with locked runtime dependencies. `shared/tools/migration/release.py`
seals, verifies and records private-side release selections. Development commits
do not activate private software. See `shared/docs/release-selection.md`.

Pinned remote bootstrap, access-denial probes and the complete Linux gate pass.
The native gate covers 3,375 passing tests across 204 targets (13 ignored); the
Python gates cover 743 shared tests plus 92 subtests and 874 broker tests. Both
frontend lint/typecheck/build/test gates pass (84 shared and 58 broker tests).
The offline Linux package rebuilt from scratch. Its sealed invented-household
workflow published a native recommendation, required explicit Check computation,
and returned identical modeled results from cache with unchanged native evidence. The separately built private installation passed facts/consumer
checks, zero-world native admission, and actual upgrade/rollback process
replacement. That rehearsal does not claim production cutover or model validity.

This repository's history was restarted on 2026-12-01 from the reviewed main tree.
Original import manifests remain provenance records for the original import, whose
history is kept privately. They are not inventories of this or later revisions.
