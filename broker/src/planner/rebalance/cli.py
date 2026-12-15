"""`portfolio rebalance …` — goal-oriented commands toward a valid proposal.

Exit codes: 0 the goal (or every assessed goal) is satisfied or the action
succeeded; 1 a goal is not satisfied; 2 the command could not run.
"""
from __future__ import annotations

from datetime import date
import json
from pathlib import Path
from typing import NoReturn

import click

from .. import clock
from . import actions, render
from .context import IDENTITY_BASES, TARGET_BASES, Context
from .goals import BY_SLUG, EXPECTED_ERRORS, GOALS, complete, evaluate, in_scope
from .records import FILING_STATUSES
from .workspace import Workspace, plain


class Failure(click.ClickException):
    exit_code = 2


def _date(_, __, value):
    try:
        return None if value is None else date.fromisoformat(value)
    except ValueError:
        raise click.BadParameter('use YYYY-MM-DD') from None


def _context(ctx) -> Context:
    obj = ctx.obj
    if obj.get('config_dir') is None:
        _fail(ctx, obj.get('config_error') or 'No broker configuration selected')
    if obj.get('workspace') is None:
        _fail(ctx, 'Select a workspace with --workspace or IBKR_REBALANCE_WORKSPACE '
                   '(create one with `portfolio rebalance --workspace DIR init --write`)')
    try:
        return Context(Workspace(obj['workspace']), obj['config_dir'], clock.today())
    except EXPECTED_ERRORS as error:
        _fail(ctx, str(error))


def _fail(ctx, message) -> NoReturn:
    """Exit 2; in JSON mode the refusal is still a parseable object."""
    if ctx.obj.get('as_json'):
        click.echo(json.dumps(dict(error=message, written=False), indent=2))
        ctx.exit(2)
    raise Failure(message)


def _use_json(ctx, _, value):
    if value:
        ctx.ensure_object(dict)['as_json'] = True


# Accepted after any command as well as on the group, so `check GOAL --json` works.
json_option = click.option('--json', is_flag=True, expose_value=False, callback=_use_json, help='Output as JSON.')


class GoalName(click.ParamType):
    """A goal by name or by its number in the diagram."""
    name = 'goal'

    def convert(self, value, param, ctx):
        by_number = {str(g.number): g.slug for g in GOALS}
        slug = by_number.get(str(value), value)
        if slug not in BY_SLUG:
            self.fail('unknown goal; use one of: ' + ', '.join(f'{g.number} {g.slug}' for g in GOALS), param, ctx)
        return slug


def _print(ctx, payload, text=None):
    if ctx.obj.get('as_json') or text is None:
        click.echo(json.dumps(plain(payload), indent=2, sort_keys=True, default=str))
    else:
        click.echo(text)


def _act(ctx, function, *args, **kwargs):
    """Run one action; expected refusals become a clean exit-2 message."""
    try:
        result = function(*args, **kwargs)
    except EXPECTED_ERRORS as error:
        _fail(ctx, str(error) or type(error).__name__)
    if not result['written'] and not ctx.obj.get('as_json'):
        click.echo('Dry run: nothing was written. Repeat with --write to record this.', err=True)
    _print(ctx, result)


write_option = click.option('--write', is_flag=True, help='Record the result. Without it this is a dry run.')


@click.group('rebalance')
@click.option('--workspace', type=click.Path(file_okay=False, path_type=Path), default=None,
              envvar='IBKR_REBALANCE_WORKSPACE', help='Rebalance workspace directory (outside the software).')
@click.option('--as-of', callback=_date, default=None,
              help='Evaluation date (YYYY-MM-DD). A date other than today can be reviewed but never exported.')
@click.option('--json', 'as_json', is_flag=True, help='Output as JSON.')
@click.pass_context
def rebalance(ctx, workspace, as_of, as_json):
    """Work through the verifiable goals that lead to a valid rebalance proposal."""
    ctx.obj['as_json'] = bool(ctx.obj.get('as_json') or as_json)
    ctx.obj['workspace'] = workspace
    if as_of is not None:
        ctx.with_resource(clock.freeze(as_of))


@rebalance.command('init')
@write_option
@json_option
@click.pass_context
def init_cmd(ctx, write):
    """Create a workspace: an empty manifest plus the operator instructions."""
    if ctx.obj.get('workspace') is None:
        _fail(ctx, 'Name the new workspace directory with --workspace')
    _act(ctx, actions.init, ctx.obj['workspace'], write)


@rebalance.command('status')
@json_option
@click.pass_context
def status_cmd(ctx):
    """Check every goal and show the progress diagram."""
    context = _context(ctx)
    results = evaluate(context)
    scoped = in_scope(results)
    steps = [step for r in scoped if r.status != 'satisfied' for step in r.next_actions()]
    payload = dict(evaluated_on=context.as_of.isoformat(), complete=complete(results),
                   met=sum(r.status == 'satisfied' for r in scoped), assessed=len(scoped),
                   goals=[r.to_dict() for r in results.values()], next_actions=steps)
    _print(ctx, payload, render.diagram(results, context.as_of.isoformat()))
    if not payload['complete']:
        ctx.exit(1)


@rebalance.command('check')
@click.argument('goal', type=GoalName())
@click.option('--replay', is_flag=True, help='proposal only: solve the pinned inputs again and compare trades.')
@json_option
@click.pass_context
def check_cmd(ctx, goal, replay):
    """Check one goal, by name or diagram number (its dependencies are checked first)."""
    if replay and goal != 'proposal':
        raise click.UsageError('--replay applies to the proposal goal')
    context = _context(ctx)
    result = evaluate(context, goal, **({'replay': True} if replay else {}))[goal]
    _print(ctx, result.to_dict(), render.detail(result))
    if result.status != 'satisfied' and not BY_SLUG[goal].external:
        ctx.exit(1)


# -- 1 Portfolio ----------------------------------------------------------------
@rebalance.group('portfolio')
def portfolio_group():
    """Goal 1: the selected IBKR report."""


@portfolio_group.command('import')
@click.argument('report', type=click.Path(exists=True, dir_okay=False, path_type=Path))
@write_option
@json_option
@click.pass_context
def portfolio_import_cmd(ctx, report, write):
    """Validate a downloaded Flex XML; with --write, activate it in the household plan."""
    _act(ctx, actions.portfolio_import, _context(ctx), report, write)


# -- 2 Compositions -------------------------------------------------------------
@rebalance.group('compositions')
def compositions_group():
    """Goal 2: dated fund holdings in the composition store."""


@compositions_group.command('refresh')
@write_option
@json_option
@click.pass_context
def compositions_refresh_cmd(ctx, write):
    """List sources due for a provider check; with --write, fetch them (private runtime only)."""
    _act(ctx, actions.compositions_refresh, _context(ctx), write)


@compositions_group.command('import')
@click.option('--symbol', required=True)
@click.option('--file', 'file', required=True, type=click.Path(exists=True, dir_okay=False, path_type=Path))
@write_option
@json_option
@click.pass_context
def compositions_import_cmd(ctx, symbol, file, write):
    """Import one provider holdings download for a registered fund."""
    _act(ctx, actions.compositions_import, _context(ctx), symbol, file, write)


@compositions_group.command('accept')
@click.option('--symbol', required=True)
@click.option('--snapshot', required=True, help='The exact pending snapshot identity.')
@click.option('--reason', required=True, help="The owner's reason for accepting the change.")
@write_option
@json_option
@click.pass_context
def compositions_accept_cmd(ctx, symbol, snapshot, reason, write):
    """Accept a quarantined composition change with a recorded reason."""
    _act(ctx, actions.compositions_accept, _context(ctx), symbol, snapshot, reason, write)


@rebalance.group('direct')
def direct_group():
    """Goals 2 and 4: identifiers for companies held directly."""


@direct_group.command('generate')
@write_option
@json_option
@click.pass_context
def direct_generate_cmd(ctx, write):
    """Build the direct-securities file from the selected broker report's own identifiers."""
    _act(ctx, actions.direct_generate, _context(ctx), write)


# -- 3 Pinned bundle ------------------------------------------------------------
@rebalance.group('bundle')
def bundle_group():
    """Goal 3: the frozen compositions a proposal is bound to."""


@bundle_group.command('freeze')
@write_option
@json_option
@click.pass_context
def bundle_freeze_cmd(ctx, write):
    """Freeze accepted compositions for every required fund and pin the bundle."""
    _act(ctx, actions.bundle_freeze, _context(ctx), write)


# -- 5 Target / mandate -----------------------------------------------------------
@rebalance.group('mandate')
def mandate_group():
    """Goal 5: benchmark, sleeve allocation and company tolerance."""


@mandate_group.command('confirm')
@click.option('--target-fund', required=True, help='Benchmark fund ticker, e.g. VT.')
@click.option('--target-basis', required=True, type=click.Choice(TARGET_BASES),
              help='How the benchmark target is formed; published_stock_only_v1 is the documented VT basis.')
@click.option('--identity-basis', required=True, type=click.Choice(IDENTITY_BASES),
              help='identifiers_only_v1 matches securities by shared CUSIP/SEDOL; '
                   'security_master_v1 requires a dated issuer registry.')
@click.option('--equity', required=True)
@click.option('--bond', required=True)
@click.option('--reit', required=True)
@click.option('--cash', required=True)
@click.option('--max-company-drift', required=True, help='Maximum company drift as a fraction of the portfolio.')
@click.option('--max-unidentified', default=None,
              help='Explicit unidentified-stock budget. Omit to require complete identification.')
@click.option('--max-ignored-fund-weight', default=None,
              help='Largest share of a fund outside its published, weighted stocks (cash, derivatives, '
                   'weightless rows) that may be ignored. Omit to ignore nothing.')
@click.option('--accept-unsourced', multiple=True, metavar='SYMBOL',
              help='A held fund with no usable source, counted wholly as unidentified stock (repeatable). '
                   'Requires --max-unidentified.')
@click.option('--confirmed-by', required=True, help='Who chose these values.')
@click.option('--note', default=None)
@write_option
@json_option
@click.pass_context
def mandate_confirm_cmd(ctx, target_fund, target_basis, identity_basis, equity, bond, reit, cash,
                        max_company_drift, max_unidentified, max_ignored_fund_weight, accept_unsourced,
                        confirmed_by, note, write):
    """Record the owner's mandate. Every value is explicit; none is defaulted."""
    _act(ctx, actions.mandate_confirm, _context(ctx), write, target_fund=target_fund, target_basis=target_basis,
         identity_basis=identity_basis, allocation=dict(equity=equity, bond=bond, reit=reit, cash=cash),
         max_company_drift_weight=max_company_drift, max_unidentified_weight=max_unidentified,
         max_ignored_fund_weight=max_ignored_fund_weight, unsourced_as_unidentified=accept_unsourced,
         confirmed_by=confirmed_by, note=note)


# -- 6 Tax configuration ----------------------------------------------------------
@rebalance.group('tax')
def tax_group():
    """Goal 6: a valid, owner-confirmed tax configuration."""


@tax_group.command('set')
@click.option('--filing-status', type=click.Choice(FILING_STATUSES), default=None)
@click.option('--niit-threshold', default=None)
@click.option('--niit-rate', default=None)
@click.option('--qualified-dividends/--no-qualified-dividends', default=None)
@click.option('--us-877a-exclusion', default=None)
@click.option('--us-877a-exclusion-year', type=int, default=None)
@write_option
@json_option
@click.pass_context
def tax_set_cmd(ctx, write, **changes):
    """Change tax_profile.yaml after proving the planner can load the result."""
    _act(ctx, actions.tax_set, _context(ctx), write, **changes)


@tax_group.command('confirm')
@click.option('--confirmed-by', required=True)
@click.option('--note', default=None)
@write_option
@json_option
@click.pass_context
def tax_confirm_cmd(ctx, confirmed_by, note, write):
    """Record that the owner reviewed the effective tax configuration."""
    _act(ctx, actions.tax_confirm, _context(ctx), confirmed_by, note, write)


# -- 7 Market snapshot ------------------------------------------------------------
@rebalance.group('quotes')
def quotes_group():
    """Goal 7: frozen, dated buy quotes."""


@quotes_group.command('freeze')
@click.option('--from', 'source', type=click.Path(exists=True, dir_okay=False, path_type=Path), default=None,
              help='JSON mapping each symbol to {"price": "…", "as_of": "YYYY-MM-DD"}. '
                   "Omit to read the planner's price feed.")
@write_option
@json_option
@click.pass_context
def quotes_freeze_cmd(ctx, source, write):
    """Pin dated quotes for every eligible purchase."""
    _act(ctx, actions.quotes_freeze, _context(ctx), source, write)


# -- 8 Policy ---------------------------------------------------------------------
@rebalance.group('policy')
def policy_group():
    """Review the trading policy used by the tax-aware optimizer."""


@policy_group.command('confirm')
@click.option('--drift-band', default=None, help='Asset-class drift band. Omit for the production default.')
@click.option('--confirmed-by', required=True)
@click.option('--note', default=None)
@write_option
@json_option
@click.pass_context
def policy_confirm_cmd(ctx, drift_band, confirmed_by, note, write):
    """Record the owner's confirmation of the effective trading policy."""
    _act(ctx, actions.policy_confirm, _context(ctx), drift_band, confirmed_by, note, write)


# -- 11 Proposal ------------------------------------------------------------------
def _proposal_context(ctx):
    context = _context(ctx)
    try:
        context.require_policy_objective()
    except EXPECTED_ERRORS as error:
        _fail(ctx, str(error))
    return context


@rebalance.command('propose')
@write_option
@json_option
@click.pass_context
def propose_cmd(ctx, write):
    """Solve, size whole shares and validate the emitted trades from pinned inputs."""
    context = _proposal_context(ctx)
    waiting = [r for r in evaluate(context, 'readiness').values() if r.status != 'satisfied']
    if waiting:
        _fail(ctx, 'Not ready to propose; unmet goals: '
                   + ', '.join(f'{r.number} {r.title} ({r.status})' for r in waiting))
    _act(ctx, actions.propose, context, write)


@rebalance.command('compare')
@click.option('--variant', type=click.Choice(['reference', 'benchmark', 'stock-trims', 'combined']), required=True)
@write_option
@json_option
@click.pass_context
def compare_cmd(ctx, variant, write):
    """Compare an independently optimized basket on the selected proposal's pinned inputs."""
    context = _proposal_context(ctx)
    waiting = [r for r in evaluate(context, 'readiness').values() if r.status != 'satisfied']
    if waiting:
        _fail(ctx, 'Comparison inputs are not ready: ' + ', '.join(r.goal for r in waiting))
    _act(ctx, actions.compare, context, variant, write)
