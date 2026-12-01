"""Refresh endpoint: /api/refresh-prices."""

from __future__ import annotations

from dataclasses import asdict

from flask import Blueprint, jsonify

from web import state
from web.schemas import RefreshPricesAck

bp = Blueprint("refresh", __name__)


@bp.route("/api/refresh-prices", methods=["POST"])
def api_refresh_prices():
    """Refresh IBKR portfolio prices. Synchronous — returns when done."""
    state._invalidate()
    state._get_state(allow_stale_prices=False)  # force live price fetch
    return jsonify(asdict(RefreshPricesAck(ok=True)))
