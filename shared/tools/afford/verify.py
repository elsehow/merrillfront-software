#!/usr/bin/env python3
"""Hard gate over `grid_afford.json` (tk sv3h0y) — exits non-zero on any breach.

The viewer's zod schema catches a malformed artifact at LOAD time, in the
browser, by rendering nothing. This runs at BUILD time instead, and checks the
things zod structurally cannot: that the grid is a complete cross-product rather
than a half-finished sweep, that every cell carries the same goal roster (a
missing id renders as "not in plan" — indistinguishable from a goal the plan
really dropped), and that the invariants the viewer's live derivations assume
actually hold.

Usage:  python3 tools/afford/verify.py <grid_afford.json> [--allow-smoke]

`--allow-smoke` waives only the futures-count floor, and `sweep.sh` passes it
when it knows it just ran a smoke sweep. A bare invocation — which is what the
documented "pull it to web/public and re-verify" step runs — does not, so an
undersampled bundle cannot be shipped by being forgotten about.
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
    # The viewer's axis tick labels are hardcoded against these bounds
    # (GiftCard.tsx / BequestPanel.tsx), so a changed bin silently mislabels
    # every bar rather than failing loudly.
    for name, want in (("gift_bins", (0.3, 100.0, 24)), ("beq_bins", (1.0, 500.0, 24))):
        b = grid.get(name)
        if not isinstance(b, dict):
            err(f"{name}: missing")
            continue
        got = (b.get("lo"), b.get("hi"), b.get("n"))
        if got != want:
            err(f"{name}: {got} != {want} — the viewer's hardcoded axis labels assume {want}")


def check_cell(key: str, c: dict, roster: set[str]) -> None:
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

    re_ess, re_goals = c.get("reserve_ess"), c.get("reserve_goals")
    need("reserve_ess", isinstance(re_ess, (int, float)) and re_ess > 0, "must be positive")
    need("reserve_goals", isinstance(re_goals, (int, float)) and re_goals > 0, "must be positive")
    if isinstance(re_ess, (int, float)) and isinstance(re_goals, (int, float)):
        # essentials + goals costs more than essentials alone; the viewer's
        # reserve knob assumes this ordering (and derives `buffer` above both).
        need(
            "reserve_goals",
            re_goals >= re_ess,
            f"essentials+goals ({re_goals}) must cost at least essentials alone ({re_ess})",
        )

    tw = c.get("tw") or {}
    need("tw", {"p5", "p50", "p95"} <= set(tw), "needs p5/p50/p95")
    if {"p5", "p50", "p95"} <= set(tw):
        need("tw", tw["p5"] <= tw["p50"] <= tw["p95"], f"not ordered: {tw}")

    goals = c.get("goals") or {}
    need("goals", set(goals) == roster, f"goal roster differs: {set(goals) ^ roster or 'n/a'}")
    for gid, g in goals.items():
        for f in ("d", "c"):
            v = g.get(f)
            need(f"goals.{gid}.{f}", isinstance(v, list) and len(v) == DECILES, "must be 10 buckets")
            if isinstance(v, list):
                need(
                    f"goals.{gid}.{f}",
                    all(isinstance(x, (int, float)) and 0 <= x <= 100 for x in v),
                    "every bucket is a percent 0..100",
                )
        need(
            f"goals.{gid}.s",
            isinstance(g.get("s"), (int, float)) and 0 <= g["s"] <= 100,
            "attainment is a percent 0..100",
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

    roster = set(next(iter(cells.values())).get("goals") or {})
    if not roster:
        err("cells: the first cell declares no goals")
    for key, c in sorted(cells.items()):
        check_cell(key, c, roster)

    meta = grid.get("meta") or {}
    if not str(meta.get("plan_hash", "")).startswith("sha256:"):
        err("meta.plan_hash: missing or not a sha256 — the grid cannot be bound to a plan")
    for f in ("generated_at", "git_rev", "engine", "seeds"):
        if not meta.get(f):
            err(f"meta.{f}: missing — the viewer renders provenance from this block")
    # "unknown" is what a `git rev-parse` in the rsync'd box tree yields. It
    # satisfies a presence check while identifying no code, which is worse than
    # absent: the footer would print it as though it meant something.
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
        f"afford verify OK — {len(cells)} lives, {len(roster)} goals, "
        f"{meta.get('seeds')} futures each, plan {meta['plan_hash'][7:19]}"
    )
    return 0


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    if len(args) != 1 or flags - {"--allow-smoke"}:
        sys.exit(__doc__)
    sys.exit(main(args[0], allow_smoke="--allow-smoke" in flags))
