# Saved fictional VT portfolio viewer

This standalone page presents retained native Rust projections. It never calls
the planning API, fetches providers, refreshes prices, or computes a proposal.
The two identity modes change the displayed native projection only. Company
labels come from the existing identity resolver; dollar values remain native
decimal strings until display formatting. Percentages and chart widths are
presentation ratios. Company drift percentage points use the total portfolio.

The exporter intentionally accepts only the current **blocked** paper result,
with matching initial holdings and allocation in both projections. It checks
every consumed file against the retained manifest before writing. A different
proposal contract requires an explicit viewer update, not fabricated after-data.
The manifest checksum detects changed inputs; it is not an independent signature
or validation of the underlying model. Source data must already be reviewed and
explicitly invented. Do not point this tool at household material.

From `shared/`, with the pinned environment and installed locked frontend packages:

```sh
PYTHONPATH=. .venv/bin/python -m tools.facts.vt_preview \
  --source /path/to/reviewed-invented-artifact \
  --destination /path/to/new-preview-directory \
  --node-modules web/node_modules
```

The destination must not exist. It contains the page, fonts and licenses, saved
view data, and a new SHA-256 export receipt. Keep generated artifacts outside git
and preserve the original artifact and import receipts. Serve this directory at
`/vt/` through the existing native web service's static directory. Preserve the
existing root page and preview relay; a second server is unnecessary.

Verification:

```sh
PYTHONPATH=. .venv/bin/python -m pytest --import-mode=importlib -q tools/facts/test_vt_preview.py
cd web
npm test
```

`npm test` includes bounded DOM interaction tests for the viewer. For a served
artifact, also check desktop/mobile layout, Microsoft drift in both modes,
original position balances, search, direction filtering and pagination. Inspect
network requests: only local static resources should be requested, never `/api/`.

The October 28 retained fixture has 267 original positions totaling $1 million.
The saved paper result has no trades or after-state. Coverage and actual VT
candidate support remain unresolved; estimates do not unlock a proposal.
