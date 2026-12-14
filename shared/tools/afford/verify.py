#!/usr/bin/env python3
"""Hard gate over `grid_afford.json` (tk sv3h0y) — exits non-zero on any breach.

Checks the complete sweep and each cell’s numeric and provenance invariants.

Usage:  python3 tools/afford/verify.py <grid_afford.json> [--allow-smoke]

`--allow-smoke` waives only the futures-count floor, and `sweep.sh` passes it
when it knows it just ran a smoke sweep. A bare invocation applies the
full futures-count requirement.
"""
import json
import re
import sys

KEY_RE = re.compile(r"^k(\d)_c([a-z]+)_h(rent|r\d)_r(\d\d)$")
DECILES = 10

errors: list[str] = []


def err(msg: str) -> None:
    errors.append(msg)


def check_bins(grid: dict) -> None:
    # Use the same fixed histogram ranges across cells and sweep outputs.
    for name, want in (("gift_bins", (0.3, 100.0, 24)), ("beq_bins", (1.0, 500.0, 24))):
        b = grid.get(name)
        if not isinstance(b, dict):
            err(f"{name}: missing")
            continue
        got = (b.get("lo"), b.get("hi"), b.get("n"))
        if got != want:
            err(f"{name}: {got} != {want}")


def check_cell(key: str, c: dict) -> None:
    def need(field, ok, why):
        if not ok:
            err(f"{key}.{field}: {why}")

    pairs = c.get("pairs")
    need("pairs", isinstance(pairs, list) and pairs, "no futures priced")
    if isinstance(pairs, list):
        need(
            "pairs",
            all(isinstance(p, list) and len(p) == 2 for p in pairs),
            "every entry must be [W2057, terminal_wealth]",
        )
        need("n", c.get("n") == len(pairs), f"n={c.get('n')} != len(pairs)={len(pairs)}")

    re_ess, re_plan = c.get("reserve_ess"), c.get("reserve_plan")
    need("reserve_ess", isinstance(re_ess, (int, float)) and re_ess > 0, "must be positive")
    need("reserve_plan", isinstance(re_plan, (int, float)) and re_plan > 0, "must be positive")
    if isinstance(re_ess, (int, float)) and isinstance(re_plan, (int, float)):
        # Reserve for total spending covers essential spending.
        need(
            "reserve_plan",
            re_plan >= re_ess,
            f"essentials+flexible ({re_plan}) must cost at least essentials alone ({re_ess})",
        )

    tw = c.get("tw") or {}
    need("tw", {"p5", "p50", "p95"} <= set(tw), "needs p5/p50/p95")
    if {"p5", "p50", "p95"} <= set(tw):
        need("tw", tw["p5"] <= tw["p50"] <= tw["p95"], f"not ordered: {tw}")

    flex = c.get("flex") or {}
    for f in ("d", "c"):
        v = flex.get(f)
        need(f"flex.{f}", isinstance(v, list) and len(v) == DECILES, "must be 10 buckets")
        if isinstance(v, list):
            need(
                f"flex.{f}",
                all(isinstance(x, (int, float)) and 0 <= x <= 100 for x in v),
                "every bucket is a percent 0..100",
            )
    need(
        "flex.s",
        isinstance(flex.get("s"), (int, float)) and 0 <= flex["s"] <= 100,
        "flexible spending paid is a percent 0..100",
    )

    ess = c.get("ess") or {}
    need("ess.s", isinstance(ess.get("s"), (int, float)), "missing")
    need("ess.c", isinstance(ess.get("c"), list) and len(ess["c"]) == DECILES, "must be 10 buckets")


def main(path: str, allow_smoke: bool = False) -> int:
    grid = json.load(open(path))

    for k in ("beq_bins", "gift_bins", "cells"):
        if k not in grid:
            err(f"top level: `{k}` missing")
    cells = grid.get("cells") or {}
    if not cells:
        err("cells: empty grid")
        print("\n".join(f"FAIL {e}" for e in errors), file=sys.stderr)
        return 1

    check_bins(grid)

    # Cell keys must parse AND tile a complete cross-product. A sweep that died
    # halfway leaves a grid that loads fine and silently answers "this
    # combination isn't priced yet" for the lives it never reached.
    axes: dict[int, set] = {0: set(), 1: set(), 2: set(), 3: set()}
    for key in cells:
        m = KEY_RE.match(key)
        if not m:
            err(f"cells: `{key}` is not a k*_c*_h*_r* cell key")
            continue
        for i, v in enumerate(m.groups()):
            axes[i].add(v)
    want = len(axes[0]) * len(axes[1]) * len(axes[2]) * len(axes[3])
    if want != len(cells):
        missing = want - len(cells)
        err(
            f"cells: {len(cells)} present but the axes span {want} lives "
            f"({missing} missing) — the sweep did not finish"
        )

    for key, c in sorted(cells.items()):
        check_cell(key, c)

    meta = grid.get("meta") or {}
    if not str(meta.get("plan_hash", "")).startswith("sha256:"):
        err("meta.plan_hash: missing or not a sha256 — the grid cannot be bound to a plan")
    for f in ("generated_at", "git_rev", "engine", "seeds"):
        if not meta.get(f):
            err(f"meta.{f}: missing provenance")
    # "unknown" is what a `git rev-parse` in the rsync'd box tree yields. It
    # passes a presence check while identifying no code.
    if str(meta.get("git_rev", "")).lower() in {"unknown", "none", "head"}:
        err(f"meta.git_rev: {meta['git_rev']!r} identifies no revision")
    if (n := meta.get("seeds")) and n < 2000 and not allow_smoke:
        err(
            f"meta.seeds: {n} futures — below the 2000 a tail read needs. This is a "
            "smoke bundle; re-sweep before shipping it (or pass --allow-smoke)."
        )

    if errors:
        print("\n".join(f"FAIL {e}" for e in errors), file=sys.stderr)
        return 1
    print(
        f"afford verify OK — {len(cells)} lives, "
        f"{meta.get('seeds')} futures each, plan {meta['plan_hash'][7:19]}"
    )
    return 0


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    if len(args) != 1 or flags - {"--allow-smoke"}:
        sys.exit(__doc__)
    sys.exit(main(args[0], allow_smoke="--allow-smoke" in flags))
