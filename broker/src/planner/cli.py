"""Portfolio CLI: the `rebalance` command group of the planner library.

The global --json flag is available to the commands in that group.
"""

from pathlib import Path

import click


def _default_config_dir() -> Path:
    from .runtime import config_dir
    return config_dir()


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
    """Portfolio CLI — prepare and review rebalancing proposals."""
    ctx.ensure_object(dict)
    try:
        ctx.obj["config_dir"] = config_dir or _default_config_dir()
    except ValueError as error:
        # `rebalance init` needs no configuration; its other commands report this cleanly.
        if ctx.invoked_subcommand != "rebalance":
            raise click.ClickException(str(error)) from error
        ctx.obj["config_dir"], ctx.obj["config_error"] = None, str(error)
    ctx.obj["as_json"] = as_json


from .rebalance.cli import rebalance as _rebalance  # noqa: E402  (registered after `main` exists)

main.add_command(_rebalance)


if __name__ == "__main__":
    main()
