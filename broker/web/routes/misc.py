"""Misc routes: SPA fallback and /api/config."""

from __future__ import annotations

from dataclasses import asdict
from pathlib import Path

from flask import Blueprint, abort, jsonify, send_from_directory

from web import state
from web.schemas import ConfigPayload

bp = Blueprint("misc", __name__)


@bp.route("/api/source-requirements")
def source_requirements():
    return send_from_directory(Path(__file__).resolve().parents[2] / 'docs',
                               'UI_WARNING_RESOLUTION.md', as_attachment=True)


@bp.route("/")
@bp.route("/<path:path>")
def serve_spa(path=""):
    if path == 'api' or path.startswith('api/'):
        abort(404)
    dist = Path(__file__).resolve().parents[2] / "static/dist"
    file = dist / path
    if file.is_dir() and (file / "index.html").is_file():
        return send_from_directory(dist, str(Path(path) / "index.html"))
    if file.is_file():
        return send_from_directory(dist, path)
    return send_from_directory(dist, "index.html")


@bp.route("/api/config")
def api_config():
    s = state._get_state()
    return jsonify(asdict(ConfigPayload(
        allocations={
            name: {k: float(v) for k, v in alloc.items()}
            for name, alloc in state.CONFIG.allocations.items()
        },
        default_allocation=state.CONFIG.default_allocation or "",
        last_refresh=s.loaded_at or None,  # state stores ISO string already
        capital_market_assumptions=state.CMA,
        equity_weights=state.CONFIG.equity_weights or {},
        brackets_year=state.TAX_PROFILE.brackets_year,
    )))
