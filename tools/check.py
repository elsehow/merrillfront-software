"""Compatibility entry point for the native development check."""
import os
from pathlib import Path
import sys

check = Path(__file__).resolve().with_name("check")
os.execv(check, [str(check), *sys.argv[1:]])
