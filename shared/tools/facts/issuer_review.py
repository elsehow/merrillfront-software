"""Reusable, evidence-bound exception dispositions. No implicit identity repair.

Reviewed notes can explain a conflict or unsupported exposure. Positive issuer
assertions use the security master importers, never this exception-note channel.
"""
from datetime import date
import hashlib
from pathlib import Path
from urllib.parse import urlsplit

from tools.comparison.contract import digest, seal
from tools.facts.security_master import observation

DISPOSITIONS = {'source_conflict', 'unsupported_instrument', 'reference_gap', 'needs_evidence'}


def _hash(raw):
    return hashlib.sha256(raw).hexdigest()


def _save(path, raw):
    if path.exists():
        if path.read_bytes() != raw:
            raise ValueError('Retained evidence changed')
    else:
        with path.open('xb') as stream:
            stream.write(raw)


def retain(raw, text, *, root, source_uri, observed_on, extraction):
    """Retain a reviewed public document and its explicitly described extraction."""
    url = urlsplit(source_uri)
    if url.scheme != 'https' or not url.hostname or url.username or url.password:
        raise ValueError('Public HTTPS source URI required')
    date.fromisoformat(observed_on)
    if not isinstance(text, str) or not text.strip() or not extraction:
        raise ValueError('Explicit text extraction and method required')
    root = Path(root)
    root.mkdir(parents=True, exist_ok=True)
    encoded = ' '.join(text.split()).encode()
    raw_id, text_id = _hash(raw), _hash(encoded)
    _save(root / (raw_id + '.raw'), raw)
    _save(root / (text_id + '.text'), encoded)
    return seal(dict(kind='public_issuer_document', schema_version=1, source_uri=source_uri,
        source_sha256=raw_id, text_sha256=text_id, observed_on=observed_on, extraction=extraction))


def validate_document(document, root):
    if seal(document) != document or document.get('kind') != 'public_issuer_document':
        raise ValueError('Changed public issuer document receipt')
    for field, suffix in [('source_sha256', '.raw'), ('text_sha256', '.text')]:
        value = document[field]
        if len(value) != 64 or any(c not in '0123456789abcdef' for c in value):
            raise ValueError('Invalid evidence digest')
        if _hash((Path(root) / (value + suffix)).read_bytes()) != value:
            raise ValueError('Changed public issuer evidence bytes')


def decision(provider, row, *, disposition, rationale, next_action, valid_from,
             valid_to, reviewed_on, citations, evidence_root):
    value = seal(dict(kind='issuer_exception_disposition', schema_version=1,
        observation=observation(provider, row), disposition=disposition,
        rationale=rationale, next_action=next_action, valid_from=valid_from,
        valid_to=valid_to, reviewed_on=reviewed_on, citations=citations))
    validate_decision(value, evidence_root)
    return value


def validate_decision(value, root):
    if (seal(value) != value or value.get('kind') != 'issuer_exception_disposition'
            or value['disposition'] not in DISPOSITIONS
            or not value['rationale'] or not value['next_action'] or not value['citations']):
        raise ValueError('Invalid or changed reviewed disposition')
    if observation(value['observation']['provider'], value['observation']['metadata']) != value['observation']:
        raise ValueError('Invalid reviewed observation')
    if (date.fromisoformat(value['valid_from']) >= date.fromisoformat(value['valid_to'])
            or date.fromisoformat(value['reviewed_on']) >= date.fromisoformat(value['valid_to'])):
        raise ValueError('Invalid review interval')
    for citation in value['citations']:
        document = citation['document']
        validate_document(document, root)
        text = (Path(root) / (document['text_sha256'] + '.text')).read_text()
        quote = citation['quote']
        if (not quote or quote != ' '.join(quote.split()) or quote not in text
                or document['observed_on'] > value['reviewed_on']):
            raise ValueError('Quote absent from retained evidence or not yet observed')


class ReviewedDispositions:
    """Validate retained evidence once per immutable review batch."""
    def __init__(self, decisions, *, evidence_root):
        from copy import deepcopy
        self.by_observation = {}
        for value in deepcopy(decisions):
            validate_decision(value, evidence_root)
            self.by_observation.setdefault(digest(value['observation']), []).append(value)

    def apply(self, provider, row, *, as_of, evaluated_on):
        """Weight changes reuse a note; changed identifiers and expiry do not."""
        as_of, evaluated_on = date.fromisoformat(as_of), date.fromisoformat(evaluated_on)
        if as_of > evaluated_on:
            raise ValueError('Future holdings cannot be reviewed')
        active = {}
        for value in self.by_observation.get(digest(observation(provider, row)), []):
            if (date.fromisoformat(value['valid_from']) <= as_of < date.fromisoformat(value['valid_to'])
                    and date.fromisoformat(value['reviewed_on']) <= evaluated_on < date.fromisoformat(value['valid_to'])):
                active[value['content_sha256']] = value
        if len(active) > 1:
            raise ValueError('Conflicting active issuer dispositions')
        from copy import deepcopy
        return deepcopy(next(iter(active.values()), None))


def apply(provider, row, decisions, *, as_of, evaluated_on, evidence_root):
    return ReviewedDispositions(decisions, evidence_root=evidence_root).apply(
        provider, row, as_of=as_of, evaluated_on=evaluated_on)
