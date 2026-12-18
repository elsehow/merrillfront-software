"""Transport to the installed Merrillfront broker readers."""
import json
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


def lot_mark(lot):
    return dict(symbol=lot.symbol, quantity=str(lot.quantity), market_price=str(lot.market_price))
