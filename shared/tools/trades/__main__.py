"""Use the same selected-life recommendation coordinator as Optimize.

Preparation binds inputs without generating futures. Run consumes the declared
search/confirmation rosters and publishes only after the shared validation.
Neither command executes trades.
"""
import argparse
import json
from pathlib import Path
from . import native_coordinator


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    prepare = commands.add_parser('prepare', help='Bind current inputs; generate no futures')
    prepare.add_argument('--plan', type=Path, required=True)
    prepare.add_argument('--context-id', required=True)
    prepare.add_argument('--selection-id', required=True)
    run = commands.add_parser('run', help='Run and validate a prepared joint search')
    run.add_argument('--plan', type=Path, required=True)
    run.add_argument('--attempt-id', required=True)
    for command in (prepare, run):
        command.add_argument('--output', type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command == 'prepare':
            result = native_coordinator.prepare(args.plan, args.context_id, args.selection_id)
        else:
            result = native_coordinator.run(args.plan, args.attempt_id)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    encoded = json.dumps(result, indent=2, allow_nan=False) + '\n'
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end='')


if __name__ == '__main__':
    main()
