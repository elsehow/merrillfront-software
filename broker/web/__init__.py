"""Flask web layer for the portfolio dashboard."""

from __future__ import annotations

import threading
from decimal import Decimal

from dotenv import load_dotenv

# Only a deliberately selected credentials file is read, before worker threads.
import os
from src.planner.runtime import location
if os.environ.get('MERRILLFRONT_ENV_FILE'):
    credentials = location('MERRILLFRONT_ENV_FILE')
    if not credentials.is_file():
        raise ValueError('Configured credentials file is missing')
    load_dotenv(credentials, override=False)

from flask import Flask, request, g, jsonify
from flask.json.provider import DefaultJSONProvider

from web import state
from web.routes import misc, portfolio, refresh, planning


class FloatDecimalProvider(DefaultJSONProvider):
    """JSON provider that serializes Decimal as float (not string)."""

    @staticmethod
    def default(o: object) -> object:
        if isinstance(o, Decimal):
            return float(o)
        return DefaultJSONProvider.default(o)


def create_app() -> Flask:
    app = Flask(__name__)
    app.json_provider_class = FloatDecimalProvider
    app.json = FloatDecimalProvider(app)

    @app.before_request
    def planning_date():
        from datetime import date
        from src.planner import clock
        value = request.args.get('as_of')
        if value:
            try:
                when = date.fromisoformat(value)
            except ValueError:
                return jsonify(error='as_of must be YYYY-MM-DD'), 400
            g.planning_clock = clock.freeze(when)
            g.planning_clock.__enter__()

    @app.teardown_request
    def restore_date(error):
        context = g.pop('planning_clock', None)
        if context is not None:
            context.__exit__(None, None, None)

    from src.planner.facts import FactsUnavailable
    from src.planner.optimizer.errors import PostconditionViolation, MissingSwapTargetError
    from src.planner.loader import ParseError

    def model_error(error):
        return jsonify(error=str(error), planning_available=False), 422

    for error_type in (FactsUnavailable, PostconditionViolation, MissingSwapTargetError, ParseError, ValueError):
        app.register_error_handler(error_type, model_error)

    app.register_blueprint(misc.bp)
    app.register_blueprint(portfolio.bp)
    app.register_blueprint(refresh.bp)
    app.register_blueprint(planning.bp)
    return app


app = create_app()


def _startup_precompute():
    try:
        with app.test_request_context():
            state._get_state(allow_stale_prices=True)
    except Exception as e:
        print(f"Startup precomputation failed: {e}")


def start_background_precompute():
    threading.Thread(target=_startup_precompute, daemon=True).start()
