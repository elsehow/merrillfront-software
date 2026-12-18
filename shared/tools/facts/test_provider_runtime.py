"""Exercise the Python glue for provider evidence kept by the native readers."""
from tools.comparison.contract import seal
from tools.facts import ishares_evidence
from tools.facts.test_provider_tables import ishares_csv


def test_ishares_wrapper_and_native_inventory_agree_on_the_observation_seal():
    raw = ishares_csv()
    result = ishares_evidence.inventory(raw, evaluated_on='2026-11-10')
    assert result == seal(result)
    assert result['source_id'] == ishares_evidence.read(raw)['content_sha256']

