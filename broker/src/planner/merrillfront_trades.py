"""Load the single Merrillfront coordinator. No local scoring/selection fallback."""
import importlib.util
import importlib
from pathlib import Path
import sys
import threading

from .runtime import resources
_lock = threading.Lock()


def module(name):
    root = resources()
    with _lock:
        loaded = sys.modules.get('merrillfront_trades')
        if loaded and Path(loaded.__file__).resolve() != root/'tools/trades/__init__.py':
            raise ValueError('Cannot switch Merrillfront installations in a running process')
        if 'merrillfront_trades' not in sys.modules:
            path = root/'tools/trades/__init__.py'
            spec = importlib.util.spec_from_file_location('merrillfront_trades', path,
                                                        submodule_search_locations=[str(path.parent)])
            if spec is None or spec.loader is None or not path.is_file():
                raise ValueError('Merrillfront trade coordinator is unavailable; check MERRILLFRONT_APP_ROOT')
            if str(root) not in sys.path:
                sys.path.insert(0, str(root))
            package = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(package)
            sys.modules[spec.name] = package
        return importlib.import_module('merrillfront_trades.'+name)
