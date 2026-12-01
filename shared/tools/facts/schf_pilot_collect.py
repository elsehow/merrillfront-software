"""Explicit, bounded serial OpenFIGI collection of public security identifiers."""
import argparse
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
import hashlib
import json
from pathlib import Path
import re
import time

from tools.comparison.contract import digest
from tools.facts.schf_identity_pilot import ENDPOINT, read_captures
from tools.facts.security_master_openfigi import _post

PATTERNS = {'ID_SEDOL': r'[A-Z0-9]{7}', 'ID_CUSIP': r'[A-Z0-9*@#]{9}',
            'ID_BB_GLOBAL': r'BBG[A-Z0-9]{9}', 'ID_ISIN': r'[A-Z]{2}[A-Z0-9]{9}[0-9]'}


def collect(root, plan, *, transport=_post, wait=time.sleep, emit=print):
    if plan['kind'] not in ('schf_public_identifier_pilot_plan', 'schf_public_identifier_followup_plan', 'public_security_identifier_plan'):
        raise ValueError('Explicit public identifier query plan required')
    jobs = [item['request'] for item in plan['queries']]
    if len(jobs) > 10000:
        raise ValueError('Pilot query plan exceeds bounded scope')
    for job in jobs:
        if (set(job) != {'idType', 'idValue'} or job['idType'] not in PATTERNS
                or not isinstance(job['idValue'], str) or not re.fullmatch(PATTERNS[job['idType']], job['idValue'])):
            raise ValueError('Only public security identifier queries are allowed')
    folder = Path(root) / 'captures'
    folder.mkdir(parents=True, exist_ok=True)
    cache, _, receipts = read_captures(folder)
    remaining = {digest(job): job for job in jobs if digest(job) not in cache}
    summary = dict(total_jobs=len(jobs), cached_jobs=len(jobs) - len(remaining), new_jobs=0, new_captures=0)
    emit(json.dumps(summary))
    sequence = max((int(path.name.split('.')[0]) + 1 for path in folder.glob('*.receipt.json')), default=0)
    remaining = list(remaining.values())
    # Resume the shared public quota, including the last failed attempt.
    not_before = None
    if receipts:
        last = receipts[-1]
        completed = last.get('completed_at', last['observed_at'])
        not_before = datetime.fromisoformat(completed) + timedelta(seconds=last.get('cooldown_seconds', 60))
    for offset in range(0, len(remaining), 10):
        batch = remaining[offset:offset + 10]
        body = json.dumps(batch, separators=(',', ':')).encode()
        for attempt in range(3):
            if not_before:
                delay = max(0, (not_before - datetime.now(timezone.utc)).total_seconds())
                if delay > 300:
                    raise ValueError('Provider cooldown exceeds this bounded step; resume later using retained receipts')
                # No single wait blocks a caller for more than 30 seconds.
                while delay > 0:
                    chunk = min(30, delay)
                    wait(chunk)
                    delay -= chunk
            prefix = f'{sequence:04d}'
            sequence += 1
            started = datetime.now(timezone.utc).isoformat()
            with (folder / (prefix + '.request.json')).open('xb') as stream:
                stream.write(body)
            try:
                status, headers, raw = transport(body)
                failure = None
            except (OSError, ValueError, TimeoutError) as error:
                status, headers, raw, failure = None, {}, b'', type(error).__name__
            headers = {k.lower(): v for k, v in headers.items()
                       if k.lower().startswith(('ratelimit', 'retry-after', 'content-type'))}
            completed = datetime.now(timezone.utc)
            delay = 3 if status == 200 else 60
            for key in ('retry-after', 'ratelimit-reset'):
                if key == 'ratelimit-reset' and str(headers.get('ratelimit-remaining')) != '0' and status != 429:
                    continue
                value = headers.get(key)
                if value is None:
                    continue
                try:
                    seconds = int(value) if str(value).isdigit() else int((parsedate_to_datetime(value) - completed).total_seconds())
                    delay = max(delay, seconds)
                except (ValueError, TypeError, OverflowError):
                    delay = max(delay, 60)
            not_before = completed + timedelta(seconds=delay)
            receipt = dict(endpoint=ENDPOINT, observed_at=started, completed_at=completed.isoformat(),
                status=status, headers=headers, failure=failure, cooldown_seconds=delay,
                request_sha256=hashlib.sha256(body).hexdigest(), response_sha256=hashlib.sha256(raw).hexdigest())
            with (folder / (prefix + '.response.json')).open('xb') as stream:
                stream.write(raw)
            with (folder / (prefix + '.receipt.json')).open('x') as stream:
                stream.write(json.dumps(receipt, indent=2) + '\n')
            summary['new_captures'] += 1
            emit(json.dumps(dict(capture=prefix, status=status, completed_jobs=offset + len(batch),
                                 planned_jobs=len(remaining), cooldown=delay)))
            if status == 200:
                answers = json.loads(raw)
                if not isinstance(answers, list) or len(answers) != len(batch):
                    raise ValueError('Misaligned public response; retained without admission')
                summary['new_jobs'] += len(batch)
                break
        else:
            raise ValueError('Stopped after three failed attempts; captures retained')
    emit(json.dumps(dict(summary, complete=True)))
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--plan', type=Path, required=True)
    args = parser.parse_args()
    collect(args.root, json.loads(args.plan.read_text()))
