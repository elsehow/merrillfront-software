"""Read a retained native per-path record and its receipt; no comparison."""
import csv
from dataclasses import dataclass
import hashlib
import math
from pathlib import Path
import json
import re

# Columns every retained per-path record carries besides `seed`.
COLUMNS = ('essential_shortfall', 'lifespan_months', 'terminal_wealth',
           'flexible_planned', 'flexible_paid')


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


@dataclass
class Sample:
    seeds: list
    essentials: list
    lifespans: list
    terminal_wealth: list
    flexible_planned: list
    flexible_paid: list
    receipt: dict


def load_sample(path):
    """Accept only bound native per-path records, with complete declared columns."""
    path = Path(path)
    receipt = json.loads(Path(str(path) + '.provenance.json').read_text())
    if receipt.get('schema_version') != 1:
        raise ValueError('unsupported provenance schema')
    for key in ('binding', 'compatibility', 'decision', 'engine', 'household',
                'futures', 'scoring', 'retained_scores'):
        if not isinstance(receipt.get(key), dict) or not receipt[key]:
            raise ValueError(f'missing provenance: {key}')
    for section, key in (('engine', 'executable_sha256'),
                         ('household', 'inputs_sha256'),
                         ('retained_scores', 'sha256')):
        if not re.fullmatch('[0-9a-f]{64}', str(receipt[section].get(key, ''))):
            raise ValueError(f'missing content identity: {section}/{key}')
    if sha256(path) != receipt['retained_scores']['sha256']:
        raise ValueError('CSV does not match receipt hash')
    for key in ('worlds', 'scoring'):
        if not receipt['compatibility'].get(key):
            raise ValueError(f'missing compatibility/{key}')
    rows = {}
    with path.open(newline='') as source:
        reader = csv.DictReader(source)
        headers = reader.fieldnames or []
        if len(headers) != len(set(headers)):
            raise ValueError('duplicate CSV header')
        if not {'seed', *COLUMNS}.issubset(headers):
            raise ValueError('missing CSV columns')
        for row in reader:
            if None in row or any(value is None for value in row.values()):
                raise ValueError('malformed CSV row')
            seed_text = row['seed']
            if not re.fullmatch('[0-9]+', seed_text):
                raise ValueError('seed must be an unsigned integer')
            seed = int(seed_text)
            if seed > 2**64 - 1 or seed in rows:
                raise ValueError('invalid or duplicate seed')
            values = {key: float(row[key]) for key in COLUMNS}
            if any(not math.isfinite(v) for v in values.values()) or any(
                    values[k] < 0 for k in COLUMNS if k != 'terminal_wealth'):
                raise ValueError('invalid per-path record')
            rows[seed] = values
    if len(rows) < 2 or receipt['futures'].get('seed_count') != len(rows):
        raise ValueError('insufficient paths or receipt path count mismatch')
    seeds = sorted(rows)
    column = lambda key: [rows[s][key] for s in seeds]
    return Sample(seeds, column('essential_shortfall'), column('lifespan_months'),
                  column('terminal_wealth'), column('flexible_planned'),
                  column('flexible_paid'), receipt)
