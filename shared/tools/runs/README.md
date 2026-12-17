# Offline planning runs

`one_tool.py draft` reads the explicitly selected capacity recipe.
`one_tool.py prepare --plan PLAN --out NEW_STUDY` copies source-relative inputs
with the same broker bundle checks used elsewhere. The installed `finplan
study-tools stage` command then materializes the declared lives, staged plans,
trials and immutable manifest. `--recipe` selects an explicit recipe instead of
the configured draft. Both paths use the configured life model, calibration and
descendant template. New manifests carry the age at which children leave home
from the declared life model. Older manifests without this field retain their
original age-23 housing check.

Use `one_tool.py run --out STUDY --bin FINPLAN --phase search` to execute a
confirmed study with the selected engine. The run command keeps search separate
from validation, binds resumption to the original manifest and engine, and
refuses to retry partial jobs. Before any job starts, Rust checks for overlap
between search and validation seeds and verifies each trial's declared roster.
A bounded smoke run requires a dedicated study
with at most two search seeds.

The coordinator continues to handle native admission, provenance and cache
orchestration. The installed `finplan study-tools` command reads already
validated observations for the Plan and Check statistics and verifies retained
reference bytes for publication. These operations generate no futures.
