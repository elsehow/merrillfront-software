#!/usr/bin/env python3
"""Stage the afford sweep's NO-GIFT corner plans (tk sv3h0y).

The afford grid asks "after your own life is paid for, how much is left to
give?" — and the viewer answers it by deriving `max(0, W2057 - reserve) / kids`
live off the swept run. The plan carries `child_gift_base` ($1M real per child
at 30) and `child_gift_stretch` (+$4M), so it already gives. Scoring it as
authored breaks that derivation in two places — measured on one cell, both arms
at the same seeds:

  * THE RESERVE SWALLOWS THE GIFT. `reserve_goals` is the PV of post-2057
    planned spending, and the gift premiums ARE post-2057 planned spending: the
    reserve goes 9.22 -> 19.03 ($M). The gift would then be "surplus left after
    setting aside the money to make the gift", which is not a quantity — and
    since the median W2057 is ~16.9, the chart would report that you can afford
    to give nothing, precisely BECAUSE you are already giving.
  * THE ESTATE LEG DOUBLE-COUNTS. Terminal wealth is measured after the gift is
    paid (26.16 -> 11.33 on the first future, 14.12 -> 1.93 on another), and
    `bequestsOf` then subtracts a derived gift from it a second time.

Note what does NOT break, because it is the obvious guess and it is wrong: W2057
itself barely moves (±0.6 on 5-38, and mostly UP, as the waterfall trims other
spending in anticipation). The gift fires at each child's 30th — 2057 and 2058 —
both AFTER the January 2057 instant, so the net worth being read is pre-gift in
either arm.

Worth knowing rather than hiding: the with-gift run answers the same question
directly and closed-loop, as goal attainment — `child_gift_base` 88%,
`child_gift_stretch` 73% at 8 futures — with the waterfall deciding affordability
month by month and the tax engine seeing the outflow. That is the alternative
ADR 0126 records as "strictly more faithful" and defers, and it is what would
make this file unnecessary.

Two edits, because the gift is declared in two places:

  * the two goals in the corner plan, which bind the spend into the waterfall;
  * the two one-shot lines in the shared children template, which are what the
    waterfall would actually pay.

Both are dropped. The filtered template and the plan's other referenced assets
(lot CSVs) are staged INTO the corners directory, because the loader resolves a
plan's relative `template:` / `lots_file:` against the plan's own directory —
`expand-uncertainty` writes the corner plans but not the files they point at.

A missing goal id or line name is FATAL rather than a no-op: a renamed gift goal
would otherwise leave the gift in the sweep and produce a grid that looks
entirely healthy while reporting a reserve twice the real one.

Usage:  python3 tools/afford/stage_nogift.py <corners_dir> <base_plan.yaml>
"""
import os
import copy
import shutil
import sys

import yaml

GIFT_GOALS = ("child_gift_base", "child_gift_stretch")
GIFT_LINES = ("gift_base_premium", "gift_stretch_premium")


class Loader(yaml.SafeLoader):
    """YAML 1.1 reads bare `on` / `off` / `yes` / `no` as booleans; the engine's
    serde reader does not, and the plan uses `fx_risk: on`. A plain round-trip
    therefore rewrites it to `true` and the next load dies with "unknown variant
    `true`, expected one of `on`, `off`, `spending_only`". Keep those four as
    strings; real `true` / `false` still parse as booleans."""


Loader.yaml_implicit_resolvers = copy.deepcopy(yaml.SafeLoader.yaml_implicit_resolvers)

for _ch in "oOyYnN":
    if _ch in Loader.yaml_implicit_resolvers:
        Loader.yaml_implicit_resolvers[_ch] = [
            (tag, rx)
            for tag, rx in Loader.yaml_implicit_resolvers[_ch]
            if tag != "tag:yaml.org,2002:bool"
        ]


def rewrite(path: str, doc) -> None:
    """Write `doc` back over `path` and prove the write survived the round-trip.

    A YAML dumper that coerces a value on the way out corrupts a plan silently —
    the sweep then either dies 20 minutes in or, worse, scores a subtly different
    household. Re-reading and comparing is cheap next to that."""
    yaml.safe_dump(doc, open(path, "w"), sort_keys=False)
    back = yaml.load(open(path), Loader=Loader)
    if back != doc:
        sys.exit(f"FATAL: writing {path} did not round-trip — the dumper altered a value")


def stage_assets(base_plan: str, corners: str) -> list[str]:
    """Copy templates, lots, opening basis and lifecycles into the corners
    directory, preserving the relative path. Returns the staged template names."""
    src_root = os.path.dirname(os.path.abspath(base_plan))
    refs, templates = set(), []
    # Parse the authored structure: inline account entries are valid YAML too.
    def collect(node):
        if isinstance(node, dict):
            for key, value in node.items():
                if key in ('template', 'lots_file', 'opening_basis_file', 'lifecycle') and isinstance(value, str):
                    refs.add(value)
                    if key == 'template':
                        templates.append(value)
                else:
                    collect(value)
        elif isinstance(node, list):
            for value in node:
                collect(value)
    with open(base_plan) as handle:
        collect(yaml.load(handle, Loader=Loader))
    for rel in sorted(refs):
        if os.path.isabs(rel) or ".." in rel.replace("\\", "/").split("/"):
            sys.exit(f"FATAL: asset path must stay relative to the plan directory: {rel}")
        src, dst = os.path.join(src_root, rel), os.path.join(corners, rel)
        if not os.path.exists(src):
            sys.exit(f"FATAL: plan references {rel} but {src} does not exist")
        os.makedirs(os.path.dirname(dst) or ".", exist_ok=True)
        shutil.copyfile(src, dst)
        print(f"staged {rel}")
    return templates


def strip_lines(template_path: str) -> None:
    doc = yaml.load(open(template_path), Loader=Loader)
    dropped = []
    for key, val in doc.items():
        if not isinstance(val, list):
            continue
        keep = [x for x in val if not (isinstance(x, dict) and x.get("name") in GIFT_LINES)]
        if len(keep) != len(val):
            dropped += [x["name"] for x in val if isinstance(x, dict) and x.get("name") in GIFT_LINES]
            doc[key] = keep
    missing = set(GIFT_LINES) - set(dropped)
    if missing:
        sys.exit(
            f"FATAL: {template_path} declares no {sorted(missing)} — the gift lines were "
            "renamed or moved, and a silent no-op here would sweep WITH the gift"
        )
    rewrite(template_path, doc)
    print(f"no-gift template: dropped {sorted(dropped)} from {template_path}")


def strip_goals(plan_path: str) -> None:
    doc = yaml.load(open(plan_path), Loader=Loader)
    goals = doc.get("goals") or []
    keep = [g for g in goals if g.get("id") not in GIFT_GOALS]
    dropped = {g["id"] for g in goals if g.get("id") in GIFT_GOALS}
    missing = set(GIFT_GOALS) - dropped
    if missing:
        sys.exit(
            f"FATAL: {plan_path} declares no {sorted(missing)} — the gift goals were "
            "renamed, and a silent no-op here would sweep WITH the gift"
        )
    doc["goals"] = keep
    rewrite(plan_path, doc)
    print(f"no-gift plan: dropped {sorted(dropped)} from {os.path.basename(plan_path)}")


def main(corners: str, base_plan: str) -> int:
    templates = stage_assets(base_plan, corners)
    for rel in templates:
        strip_lines(os.path.join(corners, rel))
    # The roster comes from ensemble.json, never from globbing `*.yaml` — that
    # directory also holds the templates and lot CSVs plan resolution needs, and
    # a glob would hand the children template to `strip_goals` (which would then
    # abort on a file that legitimately declares no goals).
    import json

    ensemble = json.load(open(os.path.join(corners, "ensemble.json")))
    plans = [os.path.join(corners, f"{i['label']}.yaml") for i in ensemble["instances"]]
    if not plans:
        sys.exit(f"FATAL: {corners}/ensemble.json enumerates no instances")
    for p in plans:
        strip_goals(p)
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1], sys.argv[2]))
