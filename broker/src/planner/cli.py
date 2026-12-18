"""Portfolio CLI — thin wrapper around the planner library.

Each subcommand loads the config bundle and (where needed) the portfolio,
then delegates to existing public APIs in the planner package. All commands
support a global --json flag for machine-readable output.
"""

import csv as _csv
import json as _json
import os
from decimal import Decimal
from pathlib import Path

import click

from . import clock
from .config import load_config, load_equivalents, load_symbol_mapping
from .exposure import calculate_exposure, exposure_percentages
from .filters import FILTERS, query_lots
from .loader import ParseError, load_portfolio
from .orders import _aggregate_sells_from_plan, compute_buy_orders, finalize_buy_orders
from .optimizer.trade_plan import deferred_consolidations
from .plan_review import review_plan

BASKET_HEADER = [
    "Action", "Quantity", "Symbol", "SecType", "Exchange",
    "Currency", "TimeInForce", "OrderType", "LmtPrice",
]


def _default_config_dir() -> Path:
    from .runtime import config_dir
    return config_dir()


def _resolve_data_paths(
    config_positions: Path | None,
    config_realized: Path | None,
    config_dir: Path,
) -> tuple[Path, Path]:
    """Return explicit paths or the exact report selected in Merrillfront."""
    positions = config_positions
    realized = config_realized
    if positions is not None and realized is not None:
        return positions, realized  # explicit paths need no facts lookup
    cfg = load_config(config_dir / "config.yaml")
    if positions is None and cfg.data_paths:
        positions = Path(cfg.data_paths["positions"])
    if realized is None and cfg.data_paths:
        realized = Path(cfg.data_paths["realized"])
    if positions is None or realized is None:
        raise click.ClickException(
            "No data paths: pass --positions/--realized, or set the `facts:` "
            "block in config.yaml (household_plan + account)."
        )
    return positions, realized


def _fmt_money(value) -> str:
    return f"${float(value):,.2f}"


@click.group()
@click.option(
    "--config-dir",
    type=click.Path(exists=True, file_okay=False, path_type=Path),
    default=None,
    help="Config directory (default: ./config).",
)
@click.option("--json", "as_json", is_flag=True, help="Output as JSON.")
@click.pass_context
def main(ctx: click.Context, config_dir: Path | None, as_json: bool) -> None:
    """Portfolio CLI — analyze and plan IBKR portfolio transitions."""
    ctx.ensure_object(dict)
    try:
        ctx.obj["config_dir"] = config_dir or _default_config_dir()
    except ValueError as error:
        # `rebalance init` needs no configuration; its other commands report this cleanly.
        if ctx.invoked_subcommand != "rebalance":
            raise click.ClickException(str(error)) from error
        ctx.obj["config_dir"], ctx.obj["config_error"] = None, str(error)
    ctx.obj["as_json"] = as_json


@main.command("load")
@click.option("--positions", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--realized", type=click.Path(exists=True, path_type=Path), default=None)
@click.pass_context
def load_cmd(ctx: click.Context, positions: Path | None, realized: Path | None) -> None:
    """Load portfolio and print a summary."""
    positions, realized = _resolve_data_paths(positions, realized, ctx.obj["config_dir"])
    portfolio = load_portfolio(positions, realized)

    if ctx.obj["as_json"]:
        click.echo(_json.dumps({
            "export_date": str(portfolio.export_date),
            "total_value": float(portfolio.total_value),
            "cash": float(portfolio.cash.amount),
            "lot_count": len(portfolio.lots),
            "symbols": sorted({lot.symbol for lot in portfolio.lots}),
        }))
        return

    symbols = {lot.symbol for lot in portfolio.lots}
    click.echo(f"Portfolio loaded: {portfolio.export_date}")
    click.echo(f"Total Value:  {_fmt_money(portfolio.total_value)}")
    click.echo(f"Cash:         {_fmt_money(portfolio.cash.amount)}")
    click.echo(f"Positions:    {len(portfolio.lots)} lots across {len(symbols)} symbols")


@main.command("check-inputs")
@click.option("--report", "source", type=click.Path(exists=True, dir_okay=False, path_type=Path), default=None,
              help="Validate one downloaded Household Snapshot Flex XML without activating it.")
@click.option("--positions", type=click.Path(exists=True, dir_okay=False, path_type=Path), default=None)
@click.option("--realized", type=click.Path(exists=True, dir_okay=False, path_type=Path), default=None)
@click.pass_context
def check_inputs_cmd(ctx: click.Context, source: Path | None, positions: Path | None, realized: Path | None) -> None:
    """Check a downloaded XML or the currently selected report.

    Uses the planner's loader and hash-bound evidence checks. Exit 1 means
    missing/invalid evidence. This does not fetch quotes, solve a plan, or
    certify order readiness; those checks still run when generating orders.
    """
    config_dir = ctx.obj["config_dir"]
    if source and (positions or realized):
        raise click.UsageError('--report cannot be combined with legacy CSV paths')
    if source is None:
        positions, realized = _resolve_data_paths(positions, realized, config_dir)
    report = {"positions": str(positions), "realized": str(realized),
              "export_date": None, "source_evidence_ready": False, "issues": []}
    try:
        if source:
            from .merrillfront_facts import check_report
            audit = check_report(source)
            report.update(source=str(source), export_date=audit['report_date'])
        else:
            portfolio = load_portfolio(positions, realized, evidence_path=config_dir / "source_evidence.yaml")
            report["export_date"] = str(portfolio.export_date) if portfolio.export_date else None
            report["issues"] = list(portfolio.data_warnings)
    except (ParseError, ValueError, OSError, KeyError, ArithmeticError) as error:
        report["issues"] = [str(error)]
    report["source_evidence_ready"] = not report["issues"]
    if ctx.obj["as_json"]:
        click.echo(_json.dumps(report))
    elif report["source_evidence_ready"]:
        click.echo(f"PASS source evidence: {report['export_date']}. Order readiness is checked separately.")
    else:
        for issue in report["issues"]:
            click.echo(f"FAIL {issue}")
    if not report["source_evidence_ready"]:
        ctx.exit(1)


@main.command("query")
@click.argument("filter_names", nargs=-1)
@click.option("--positions", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--realized", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--symbol", default=None, help="Restrict to a single ticker.")
@click.option(
    "--sort",
    type=click.Choice(["unrealized_pnl", "market_value", "symbol"]),
    default=None,
    help="Sort key. Numeric sorts are descending; symbol is ascending.",
)
@click.option("--limit", type=int, default=None, help="Max rows to print.")
@click.pass_context
def query_cmd(
    ctx: click.Context,
    filter_names: tuple[str, ...],
    positions: Path | None,
    realized: Path | None,
    symbol: str | None,
    sort: str | None,
    limit: int | None,
) -> None:
    """Query tax lots with chained filters.

    Available filters: losses, gains, short_term, long_term, converting_soon.

    Examples:

        portfolio query
        portfolio query losses
        portfolio query losses short_term
        portfolio query --symbol VTI
    """
    positions, realized = _resolve_data_paths(positions, realized, ctx.obj["config_dir"])
    portfolio = load_portfolio(positions, realized)

    lots = list(portfolio.lots)
    if symbol:
        lots = [lot for lot in lots if lot.symbol == symbol.upper()]

    if filter_names:
        for name in filter_names:
            if name not in FILTERS:
                raise click.ClickException(
                    f"Unknown filter: '{name}'. Available: {sorted(FILTERS)}"
                )
        lots = query_lots(lots, list(filter_names))

    if sort == "unrealized_pnl":
        lots = sorted(lots, key=lambda l: l.unrealized_pnl, reverse=True)
    elif sort == "market_value":
        lots = sorted(lots, key=lambda l: l.market_value, reverse=True)
    elif sort == "symbol":
        lots = sorted(lots, key=lambda l: l.symbol)

    if limit:
        lots = lots[:limit]

    if ctx.obj["as_json"]:
        click.echo(_json.dumps([
            {
                "symbol": lot.symbol,
                "quantity": float(lot.quantity),
                "cost_basis": float(lot.cost_basis),
                "market_value": float(lot.market_value),
                "unrealized_pnl": float(lot.unrealized_pnl),
                "is_long_term": lot.is_long_term(),
                "days_until_long_term": lot.days_until_long_term(),
            }
            for lot in lots
        ]))
        return

    if not lots:
        click.echo("No lots match the query.")
        return

    click.echo(f"{'SYMBOL':<8} {'QTY':>8} {'COST':>14} {'VALUE':>14} {'P&L':>14} {'TERM':>5}")
    click.echo("-" * 67)
    for lot in lots:
        term = "LT" if lot.is_long_term() else "ST"
        click.echo(
            f"{lot.symbol:<8} "
            f"{float(lot.quantity):>8.2f} "
            f"{_fmt_money(lot.cost_basis):>14} "
            f"{_fmt_money(lot.market_value):>14} "
            f"{_fmt_money(lot.unrealized_pnl):>14} "
            f"{term:>5}"
        )
    click.echo("-" * 67)
    total_value = sum((lot.market_value for lot in lots), Decimal("0"))
    total_pnl = sum((lot.unrealized_pnl for lot in lots), Decimal("0"))
    click.echo(
        f"{'TOTAL':<8} {'':>8} {'':>14} "
        f"{_fmt_money(total_value):>14} {_fmt_money(total_pnl):>14}"
    )


@main.command("exposure")
@click.option("--positions", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--realized", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--target", default=None, help="Named allocation in config.yaml (default: default_allocation).")
@click.pass_context
def exposure_cmd(
    ctx: click.Context,
    positions: Path | None,
    realized: Path | None,
    target: str | None,
) -> None:
    """Show current asset class exposure vs target allocation."""
    config_dir = ctx.obj["config_dir"]
    cfg = load_config(config_dir / "config.yaml")
    mapping = load_symbol_mapping(config_dir / "symbol_mapping.yaml")

    positions, realized = _resolve_data_paths(positions, realized, config_dir)
    portfolio = load_portfolio(positions, realized)

    exp = calculate_exposure(list(portfolio.lots), mapping)
    pct = exposure_percentages(exp)

    target_name = target or cfg.default_allocation
    if target_name == 'merrillfront':
        from .plan_allocation import target as plan_target, weights
        try:
            target_alloc = weights(plan_target(portfolio,cfg,mapping))
        except ValueError as error:
            raise click.ClickException(str(error)) from error
    else:
        target_alloc = cfg.allocations.get(target_name) if target_name else None

    if ctx.obj["as_json"]:
        click.echo(_json.dumps({
            "target_name": target_name,
            "current": {k: float(v) for k, v in pct.items()},
            "target": {k: float(v) for k, v in target_alloc.items()} if target_alloc else None,
        }))
        return

    classes = set(pct.keys())
    if target_alloc:
        classes |= set(target_alloc.keys())

    click.echo(f"{'ASSET CLASS':<20} {'CURRENT':>10} {'TARGET':>10} {'DRIFT':>10}")
    click.echo("-" * 52)
    for ac in sorted(classes):
        current = pct.get(ac, Decimal("0"))
        tgt = target_alloc.get(ac, Decimal("0")) if target_alloc else None
        drift = (current - tgt) if tgt is not None else None
        cur_s = f"{float(current):.1%}"
        tgt_s = f"{float(tgt):.1%}" if tgt is not None else "-"
        drift_s = f"{float(drift):+.1%}" if drift is not None else "-"
        click.echo(f"{ac:<20} {cur_s:>10} {tgt_s:>10} {drift_s:>10}")


def _selected_or_finalized(portfolio, cfg, mapping, equivalents, target, config_dir):
    workspace = os.environ.get('IBKR_REBALANCE_WORKSPACE')
    if workspace:
        from .rebalance.selected import selected_with_model
        try:
            return selected_with_model(workspace, config_dir, portfolio, target)
        except ValueError as error:
            raise click.ClickException(str(error)) from error

    from .planning_inputs import attach_shared_review, shared_inputs
    from .transition import compute_transition_plan
    if cfg.facts is None:
        raise click.ClickException('Planning requires shared household facts and native Canadian basis.')
    inputs, model, warnings = shared_inputs(portfolio, cfg, mapping, equivalents, target, config_dir)
    plan = compute_transition_plan(inputs)
    orders = compute_buy_orders(plan, portfolio, cfg)
    plan = finalize_buy_orders(plan, portfolio, orders, cfg, mapping, target)
    return attach_shared_review(plan, inputs, model, warnings), orders, model


def _echo_deferred(plan) -> None:
    for symbol, long_term_on in plan.deferred_for_lt:
        click.echo(f"Held back for the long-term rate: {symbol} until {long_term_on}")


@main.command("plan")
@click.option("--positions", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--realized", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--target", default=None, help="Named allocation in config.yaml (default: default_allocation).")
@click.pass_context
def plan_cmd(
    ctx: click.Context,
    positions: Path | None,
    realized: Path | None,
    target: str | None,
) -> None:
    """Run the optimizer and print the proposed TradePlan."""
    config_dir = ctx.obj["config_dir"]
    cfg = load_config(config_dir / "config.yaml")
    mapping = load_symbol_mapping(config_dir / "symbol_mapping.yaml")
    equivalents = load_equivalents(config_dir / "equivalents.yaml")

    positions, realized = _resolve_data_paths(positions, realized, config_dir)
    evidence = config_dir / 'source_evidence.yaml' if os.environ.get('IBKR_REBALANCE_WORKSPACE') else None
    portfolio = load_portfolio(positions, realized, evidence_path=evidence)

    target_name = target or cfg.default_allocation
    if not target_name or target_name not in cfg.allocations:
        raise click.ClickException(
            f"Unknown allocation: {target_name!r}. Available: {sorted(cfg.allocations)}"
        )
    if target_name == 'merrillfront':
        from .plan_allocation import target as plan_target, weights
        try:
            target_alloc = weights(plan_target(portfolio,cfg,mapping))
        except ValueError as error:
            raise click.ClickException(str(error)) from error
    else:
        target_alloc = cfg.allocations[target_name]

    plan, orders, _ = _selected_or_finalized(portfolio, cfg, mapping, equivalents, target_alloc, config_dir)

    review = review_plan(plan, portfolio, orders)
    if ctx.obj["as_json"]:
        click.echo(_json.dumps({
            "review": review,
            "solver_status": plan.solver_status,
            "target": target_name,
            "sells": [
                {
                    "symbol": s.symbol,
                    "asset_class": s.asset_class,
                    "market_value": s.market_value,
                    "pnl": s.pnl,
                    "action": s.action,
                    "lot_idx": s.lot_idx,
                }
                for s in plan.sells
            ],
            "buys": [
                {"symbol": b.symbol, "asset_class": b.asset_class, "dollars": b.dollars}
                for b in plan.buys
            ],
            "stats": {
                "net_benefit": plan.net_benefit,
                "tax_alpha": plan.tax_alpha,
                "total_losses_harvested": plan.total_losses_harvested,
                "total_gains_realized": plan.total_gains_realized,
                "transaction_cost": plan.transaction_cost,
            },
            "deferred_consolidations": deferred_consolidations(plan),
        }, default=str))
        return

    click.echo(f"Reviewed plan {review['plan_id']}")
    if not plan.sells and not plan.buys:
        click.echo("No trades — portfolio already at target.")
        _echo_deferred(plan)
        return

    if plan.sells:
        click.echo("SELLS:")
        click.echo(f"{'SYMBOL':<8} {'VALUE':>14} {'P&L':>14} {'ACTION':>14}")
        click.echo("-" * 52)
        for s in plan.sells:
            click.echo(
                f"{s.symbol:<8} "
                f"{_fmt_money(s.market_value):>14} "
                f"{_fmt_money(s.pnl):>14} "
                f"{s.action:>14}"
            )
        click.echo()

        sell_agg = _aggregate_sells_from_plan(
            plan, portfolio, equivalents=equivalents, as_of=clock.today()
        )
        click.echo("PER-SYMBOL SUMMARY:")
        click.echo(
            f"{'SYMBOL':<8} {'SHARES':>12} {'EST. VALUE':>14} "
            f"{'P&L':>12} {'IBKR LOT METHOD':>18} {'WARNINGS':<24}"
        )
        click.echo("-" * 92)
        for sym, agg in sorted(sell_agg.items()):
            warnings = ",".join(agg.warnings) or "—"
            click.echo(
                f"{sym:<8} "
                f"{agg.quantity:>12.4f} "
                f"{_fmt_money(agg.market_value):>14} "
                f"{_fmt_money(agg.pnl):>12} "
                f"{'All lots' if agg.is_full_liquidation else 'Specific lots':>18} "
                f"{warnings:<24}"
            )
        click.echo()

    if plan.buys:
        click.echo("BUYS:")
        click.echo(f"{'SYMBOL':<8} {'CLASS':<14} {'DOLLARS':>14}")
        click.echo("-" * 38)
        for b in plan.buys:
            click.echo(
                f"{b.symbol:<8} {b.asset_class:<14} {_fmt_money(b.dollars):>14}"
            )
        click.echo()

    click.echo(f"Solver status:           {plan.solver_status}")
    if plan.verification:
        click.echo(f"Verification:            {plan.verification}")
    click.echo(f"Conditional before-credit benefit: {_fmt_money(plan.net_benefit)}")
    for warning in plan.planning_warnings:
        click.echo(warning)
    click.echo(f"Tax alpha:               {_fmt_money(plan.tax_alpha)}")
    click.echo(f"Losses harvested:        {_fmt_money(plan.total_losses_harvested)}")
    click.echo(f"Gains realized:          {_fmt_money(plan.total_gains_realized)}")
    click.echo(f"Transaction cost:        {_fmt_money(plan.transaction_cost)}")
    _echo_deferred(plan)


@main.command("export")
@click.option("--positions", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--realized", type=click.Path(exists=True, path_type=Path), default=None)
@click.option("--target", default=None, help="Named allocation in config.yaml (default: default_allocation).")
@click.option(
    "--output",
    type=click.Path(path_type=Path),
    default=Path("data/basket.csv"),
    help="Output stem for .review.json and .zip (default: data/basket).",
)
@click.option("--plan-id", help="Identifier displayed by portfolio plan. Required for a selected workspace.")
@click.option("--pretrade-accounting", type=click.Path(path_type=Path, dir_okay=False),
              help="Opening accounting evidence required for order export.")
@click.pass_context
def export_cmd(
    ctx: click.Context,
    positions: Path | None,
    realized: Path | None,
    target: str | None,
    output: Path,
    plan_id: str | None,
    pretrade_accounting: Path | None,
) -> None:
    """Check the reviewed trades on native books before writing the order bundle."""
    config_dir = ctx.obj["config_dir"]
    cfg = load_config(config_dir / "config.yaml")
    mapping = load_symbol_mapping(config_dir / "symbol_mapping.yaml")
    equivalents = load_equivalents(config_dir / "equivalents.yaml")

    positions, realized = _resolve_data_paths(positions, realized, config_dir)
    evidence = config_dir / 'source_evidence.yaml' if os.environ.get('IBKR_REBALANCE_WORKSPACE') else None
    portfolio = load_portfolio(positions, realized, evidence_path=evidence)

    target_name = target or cfg.default_allocation
    if not target_name or target_name not in cfg.allocations:
        raise click.ClickException(
            f"Unknown allocation: {target_name!r}. Available: {sorted(cfg.allocations)}"
        )

    if target_name == 'merrillfront':
        from .plan_allocation import target as plan_target, weights
        try:
            target_alloc = weights(plan_target(portfolio,cfg,mapping))
        except ValueError as error:
            raise click.ClickException(str(error)) from error
    else:
        target_alloc = cfg.allocations[target_name]
    plan, orders, model = _selected_or_finalized(portfolio, cfg, mapping, equivalents, target_alloc, config_dir)
    review = review_plan(plan, portfolio, orders)
    if (os.environ.get("IBKR_REBALANCE_WORKSPACE") or plan_id is not None) and plan_id != review["plan_id"]:
        raise click.ClickException("Supply the current reviewed --plan-id from portfolio plan.")
    output.parent.mkdir(parents=True, exist_ok=True)
    review_path = output.with_suffix('.review.json')
    review_bytes = _json.dumps(review, indent=2, default=str).encode()
    review_path.write_bytes(review_bytes)
    if review['export_blockers']:
        raise click.ClickException(f"Draft review written to {review_path}. Orders blocked: " + ' '.join(review['export_blockers']))
    # Never combine sell proceeds and buys into an immediately executable
    # basket. These stages need an intervening fill/lot/cash reconciliation.
    import io
    import zipfile
    bundle_path = output.with_suffix('.zip')
    sells = _aggregate_sells_from_plan(plan, portfolio, equivalents=equivalents)
    from .optimizer.native import export_order_terms
    from .pretrade import assess_export

    try:
        terms = export_order_terms(
            portfolio,
            sales={symbol: dict(value=Decimal(str(sale.market_value)), shares=Decimal(str(sale.quantity)))
                   for symbol, sale in sells.items()},
            buys=[dict(shares=o.shares, dollars=o.dollars) for o in orders],
            reserve=cfg.min_cash_reserve, limit_buffer=cfg.buy_limit_buffer,
            minimum=cfg.min_commission, commission=cfg.commission_per_share,
            spread=cfg.estimated_spread_pct,
        )
        include_buys = terms['include_buys']
        request, receipt = assess_export(
            portfolio, cfg, model, plan, orders, sells, include_buys, review, pretrade_accounting
        )
    except (OSError, ValueError) as error:
        raise click.ClickException(f"Orders blocked by native pretrade review. {error}") from error
    csv_file = io.StringIO()
    writer = _csv.writer(csv_file)
    writer.writerow(BASKET_HEADER)
    for symbol, agg in sorted(sells.items()):
        writer.writerow(['SELL', format(Decimal(str(agg.quantity)), 'f'), symbol, 'STK', 'SMART',
                         'USD', 'DAY', 'LMT', terms['sale_limits'][symbol]])
    lots_file = io.StringIO()
    if review['specific_lots']:
        lot_writer = _csv.DictWriter(lots_file, fieldnames=list(review['specific_lots'][0]))
        lot_writer.writeheader()
        lot_writer.writerows(review['specific_lots'])
    buy_file = io.StringIO()
    buy_writer = _csv.writer(buy_file)
    buy_writer.writerow(BASKET_HEADER)
    if include_buys:
        for o in orders:
            buy_writer.writerow(['BUY', o.shares, o.symbol, 'STK', 'SMART', 'USD', 'DAY', 'LMT', str(o.limit_price)])
    else:
        click.echo('Buy orders omitted: reconcile sales/FX and import fresh exports before regenerating buys.')
    with zipfile.ZipFile(bundle_path, 'w') as bundle:
        bundle.writestr('sells.csv', csv_file.getvalue())
        bundle.writestr('buys-from-current-usd-only.csv', buy_file.getvalue())
        bundle.writestr('specific-lots.csv', lots_file.getvalue())
        bundle.writestr('review.json', review_bytes)
        bundle.writestr('opening-trades.json', request)
        bundle.writestr('pretrade.json', _json.dumps(receipt, indent=2))
        bundle.writestr('READ-FIRST.txt', '\n'.join(review['review_instructions']))
    click.echo(f'Exported reviewed plan {review["plan_id"]} to {bundle_path}')


@main.command("config")
@click.pass_context
def config_cmd(ctx: click.Context) -> None:
    """Show resolved configuration."""
    config_dir = ctx.obj["config_dir"]
    cfg = load_config(config_dir / "config.yaml")

    if ctx.obj["as_json"]:
        click.echo(_json.dumps({
            "config_dir": str(config_dir),
            "default_allocation": cfg.default_allocation,
            "allocations": sorted(cfg.allocations.keys()),
            "eligible_funds": cfg.eligible_funds,
            "tolerance": float(cfg.tolerance),
            "tax_rates": {
                "short_term": float(cfg.tax_rates.short_term),
                "long_term": float(cfg.tax_rates.long_term),
            },
            "data_paths": cfg.data_paths,
        }))
        return

    click.echo(f"Config directory:    {config_dir}")
    click.echo(f"Default allocation:  {cfg.default_allocation}")
    click.echo(f"Allocations:         {', '.join(sorted(cfg.allocations.keys()))}")
    click.echo(f"Eligible funds:      {', '.join(cfg.eligible_funds)}")
    click.echo(f"Tolerance:           {float(cfg.tolerance):.1%}")
    click.echo("Tax rates:")
    click.echo(f"  Short-term:        {float(cfg.tax_rates.short_term):.0%}")
    click.echo(f"  Long-term:         {float(cfg.tax_rates.long_term):.0%}")
    if cfg.data_paths:
        click.echo("Data paths:")
        click.echo(f"  Positions:         {cfg.data_paths.get('positions', 'not set')}")
        click.echo(f"  Realized:          {cfg.data_paths.get('realized', 'not set')}")
    else:
        click.echo("Data paths:          not configured")


from .rebalance.cli import rebalance as _rebalance  # noqa: E402  (registered after `main` exists)

main.add_command(_rebalance)


if __name__ == "__main__":
    main()
