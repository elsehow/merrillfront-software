#!/usr/bin/env python3
"""Overlay Pareto frontiers from multiple BO study output directories.

Reads `frontier.json` (or all `<strategy>/trials.jsonl`) from each
`--study` directory and renders a single scatter plot in the
"higher-is-better" (max) frame:

    X = -flex_es_hr_l2
    Y = nw_cvar_oct_2040  (already maximize; no negation)

One color per strategy (tpaw, spawglide). One marker per study label
(typically used for depth=0 vs depth=1 in v1.1.5 spike validation).

Usage:
    python tools/plot_frontier.py \\
        --study /tmp/v115-d0 --study /tmp/v115-d1 \\
        --labels depth0,depth1 \\
        --out docs/figures/2026-05-18-v1.1.5-frontier-by-depth.png
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Iterable

import matplotlib.pyplot as plt


STRATEGY_COLORS = {
    "tpaw": "tab:blue",
    "spawglide": "tab:orange",
}

# Distinct markers per study; falls back to cyclic if more labels.
STUDY_MARKERS = ["o", "s", "^", "D", "v"]


def load_frontier(study_dir: Path) -> list[dict]:
    """Load merged frontier records from `<study_dir>/frontier.json`."""
    fjson = study_dir / "frontier.json"
    if not fjson.exists():
        raise FileNotFoundError(f"{fjson} missing — was the BO study run?")
    return json.loads(fjson.read_text())


def load_all_trials(study_dir: Path) -> list[dict]:
    """Load every successful trial from `<study_dir>/<strategy>/trials.jsonl`.

    Returns records with a `strategy` key injected from the subdir name.
    Skips records where `raw is None` (TrialError).
    """
    records: list[dict] = []
    for strat_dir in sorted(p for p in study_dir.iterdir() if p.is_dir()):
        trials = strat_dir / "trials.jsonl"
        if not trials.exists():
            continue
        for line in trials.read_text().splitlines():
            rec = json.loads(line)
            if rec.get("raw") is None:
                continue
            rec = dict(rec)
            rec["strategy"] = strat_dir.name
            records.append(rec)
    return records


def plot(
    studies: list[Path],
    labels: list[str],
    out: Path,
    title: str,
    caption: str,
) -> None:
    fig, ax = plt.subplots(figsize=(8, 6))

    strategies_seen: set[str] = set()
    labels_seen: set[str] = set()

    for study_dir, label, marker in zip(studies, labels, _cycle_markers(len(studies))):
        # All-trials cloud (small, faint) — shows the search space the BO
        # explored. Useful for spike validation because the canonical
        # household frontier can collapse to a single point along an axis.
        trials = load_all_trials(study_dir)
        for rec in trials:
            strat = rec["strategy"]
            raw = rec["raw"]
            ax.scatter(
                -raw["flex_es_hr_l2"], raw["nw_cvar_oct_2040"],
                color=STRATEGY_COLORS.get(strat, "tab:gray"),
                marker=marker,
                s=20, alpha=0.25, edgecolors="none",
            )
            strategies_seen.add(strat)
            labels_seen.add(label)
        # Pareto frontier (large, bold) on top
        frontier = load_frontier(study_dir)
        for rec in frontier:
            strat = rec["strategy"]
            raw = rec["raw"]
            ax.scatter(
                -raw["flex_es_hr_l2"], raw["nw_cvar_oct_2040"],
                color=STRATEGY_COLORS.get(strat, "tab:gray"),
                marker=marker,
                s=140, alpha=0.95,
                edgecolors="black", linewidths=1.2,
            )

    # Build a two-axis legend: one for strategy (color), one for study (marker)
    legend_handles = []
    for strat in sorted(strategies_seen):
        legend_handles.append(
            plt.Line2D(
                [0], [0], marker="o", color="w",
                markerfacecolor=STRATEGY_COLORS.get(strat, "tab:gray"),
                markersize=10, label=f"strategy: {strat}",
            )
        )
    for label, marker in zip(labels, _cycle_markers(len(studies))):
        if label not in labels_seen:
            continue
        legend_handles.append(
            plt.Line2D(
                [0], [0], marker=marker, color="black",
                markerfacecolor="white", markersize=10,
                linestyle="none", label=f"study: {label}",
            )
        )
    ax.legend(handles=legend_handles, loc="best", fontsize=9)

    ax.set_xlabel("-flex_es_hr_l2  (higher = better; less flex shortfall)")
    ax.set_ylabel("nw_cvar_oct_2040  (higher = better; larger household net worth CVaR @ Oct 2040)")
    ax.set_title(title)
    ax.grid(True, alpha=0.3)

    if caption:
        fig.text(0.5, 0.01, caption, ha="center", fontsize=8, style="italic")

    fig.tight_layout(rect=(0, 0.04, 1, 1))
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=140)
    print(f"wrote {out}")


def _cycle_markers(n: int) -> Iterable[str]:
    return [STUDY_MARKERS[i % len(STUDY_MARKERS)] for i in range(n)]


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--study", action="append", required=True, type=Path,
                   help="BO study output dir (repeat per study).")
    p.add_argument("--labels", required=True,
                   help="Comma-separated labels matching --study order.")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--title", default="v1.1.5 frontier comparison: depth=0 vs depth=1")
    p.add_argument("--caption", default="")
    args = p.parse_args()

    labels = [s.strip() for s in args.labels.split(",")]
    if len(labels) != len(args.study):
        raise SystemExit(
            f"--labels count ({len(labels)}) must match --study count ({len(args.study)})"
        )

    plot(args.study, labels, args.out, args.title, args.caption)


if __name__ == "__main__":
    main()
