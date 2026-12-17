"""Transport to the installed Merrillfront broker readers."""
import json
from pathlib import Path
import subprocess

from .runtime import location


def importer_path():
    return location('MERRILLFRONT_BIN_DIR') / 'mf-broker-import'


def read_native(*arguments, body=None):
    binary = importer_path()
    if not binary.is_file():
        raise ValueError('MERRILLFRONT_BIN_DIR must contain mf-broker-import')
    try:
        response = subprocess.run([binary, *arguments], text=True, capture_output=True,
                                  input=json.dumps(body, default=str) if body is not None else None,
                                  timeout=30, check=True)
        return json.loads(response.stdout)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = getattr(error, 'stderr', None) or str(error)
        raise ValueError(f'Merrillfront report verification failed: {detail.strip()}') from error


def check_report(source):
    """Validate a downloaded XML report."""
    report = read_native('flex', 'check', Path(source).resolve())
    if (not isinstance(report, dict) or report.get('schema_version') != 2
            or report.get('source_format') != 'ibkr-flex-xml'):
        raise ValueError('Unsupported Merrillfront report response')
    return report


def lot_mark(lot):
    return dict(symbol=lot.symbol, quantity=str(lot.quantity), market_price=str(lot.market_price))
