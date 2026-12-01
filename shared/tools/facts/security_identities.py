"""Reviewable direct-security metadata from pinned public fund constituents.

Ticker equality only generates candidates, never an automatic identity decision.
A caller must select a specific candidate (or leave it unresolved) for every
security. Company/ADR limitations remain those of the existing identity resolver.
"""
from copy import deepcopy
import hashlib
from pathlib import Path

from tools.comparison.contract import digest, seal
from tools.facts.compositions import load_bundle
from tools.facts.exposures import Identities


def candidates(bundle, securities):
    """Return exact-ticker candidates with source evidence; do not rank or select."""
    funds, _ = load_bundle(bundle)
    symbols = [r['ticker'] for r in securities]
    if (any(not isinstance(s, str) or not s.strip() for s in symbols)
            or len(set(symbols)) != len(symbols)):
        raise ValueError('Declare distinct nonempty direct-security tickers')
    ids = Identities([r for fund in funds.values() for r in fund['rows']])
    matches = {s: {} for s in symbols}
    for symbol, fund in sorted(funds.items()):
        for row in fund['rows']:
            ticker = row.get('ticker')
            if ticker not in matches:
                continue
            company, inferred = ids.resolve(row)
            # Do not turn one ticker estimate into authoritative public metadata.
            if company is None or inferred:
                continue
            metadata = {k: row.get(k, '') for k in ('ticker', 'name', 'cusip', 'sedol', 'country')}
            key = digest(metadata)
            candidate = matches[ticker].setdefault(key, dict(metadata=metadata, company=company, evidence=[]))
            candidate['evidence'].append(dict(fund=symbol,
                snapshot_id=bundle['snapshots'][symbol]['content_sha256'], row_id=digest(row)))
    return {s: [seal(v) for _, v in sorted(matches[s].items())] for s in symbols}


def review(bundle, securities, choices, reason):
    """Record explicit candidate content IDs, with None for unresolved symbols.

    This is a reproducible software input, not proof of perfect entity resolution
    or an authorization/signature system. Never choose a candidate by list index.
    """
    options = candidates(bundle, securities)
    if set(choices) != set(options):
        raise ValueError('Record a decision, including unresolved, for every security')
    if not isinstance(reason, str) or not reason.strip():
        raise ValueError('Record the identity review rationale')
    decisions, direct = {}, []
    for symbol, identity in sorted(choices.items()):
        if identity is None:
            decisions[symbol] = None
            continue
        selected = next((c for c in options[symbol] if c['content_sha256'] == identity), None)
        if selected is None:
            raise ValueError('Selected candidate is absent or changed: ' + symbol)
        decisions[symbol] = selected
        direct.append(deepcopy(selected['metadata']))
    return seal(dict(schema_version=1, kind='direct_security_identity_review',
        implementation_id=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        composition_id=bundle['composition_id'], securities=deepcopy(securities),
        candidates_id=digest(options), decisions=decisions, direct_rows=direct, reason=reason))


def reviewed_rows(bundle, securities, receipt):
    """Verify review/content dependencies before handing metadata to projection."""
    try:
        if seal(receipt) != receipt:
            raise ValueError('Changed identity review')
        choices = {s: c['content_sha256'] if c else None for s, c in receipt['decisions'].items()}
        expected = review(bundle, securities, choices, receipt['reason'])
        if expected != receipt:
            raise ValueError('Identity review dependencies changed; re-review required')
        return deepcopy(receipt['direct_rows'])
    except (KeyError, TypeError, AttributeError) as exc:
        raise ValueError('Malformed identity review') from exc
