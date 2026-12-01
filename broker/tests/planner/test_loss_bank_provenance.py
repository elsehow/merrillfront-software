"""Invented evidence ledger: document hashes, provenance and governing-entry rules."""

import hashlib
from decimal import Decimal
from pathlib import Path

import pytest
import yaml



@pytest.fixture(scope="module")
def cfg(tmp_path_factory):
    from .test_config import _sibling_plan
    from src.planner.config import load_config
    root = tmp_path_factory.mktemp('invented-ledger')
    with pytest.MonkeyPatch.context() as settings:
        settings.delenv('MERRILLFRONT_PLAN', raising=False)
        value = load_config(_sibling_plan(root))
    directory = value.facts.notices_dir
    directory.mkdir(parents=True)
    entries = []
    for year, balance in [(2023, 900), (2025, 1200)]:
        name = f'invented-{year}.txt'
        text = f'Invented test record: unused allowable losses {balance:,} CAD.'
        (directory/name).write_text(text)
        entries.append(dict(tax_year=year, provenance='document', document=name,
            sha256=hashlib.sha256(text.encode()).hexdigest(),
            unused_balance_cad=balance, quote=text))
    entries.append(dict(tax_year=2026, provenance='attested', unused_balance_cad=5000,
        quote='Invented unverified balance 5,000', attested_by='fixture author', attested_on='2026-01-01'))
    ledger = dict(member=value.facts.owner, basis='allowable',
        basis_quote='Invented ledger of amounts usable against taxable capital gains',
        loss_origin=dict(year=2021, source='Invented sale', provenance='attested',
            attested_by='fixture author', attested_on='2026-01-01', quote='Invented loss origin'),
        notices=entries)
    (directory/'notices.yaml').write_text(yaml.safe_dump(ledger))
    return value


@pytest.fixture(scope="module")
def notices_dir(cfg) -> Path:
    return cfg.facts.notices_dir


@pytest.fixture(scope="module")
def ledger(notices_dir):
    return yaml.safe_load((notices_dir / "notices.yaml").read_text())


@pytest.fixture(scope="module")
def entries(ledger):
    out = ledger["notices"]
    assert out, "at least one entry is required"
    return out


def test_basis_is_recorded(ledger):
    """The basis is the thing that was ambiguous. It must be stated."""
    assert ledger["basis"] == "allowable"
    assert "taxable capital gains" in ledger["basis_quote"]


def test_ledger_names_its_member(ledger, cfg):
    """The ledger governs one member's bank — the account owner's."""
    assert ledger["member"] == cfg.facts.owner


def test_every_entry_declares_its_provenance(entries):
    for n in entries:
        assert n.get("provenance") in ("document", "attested"), (
            f"{n['tax_year']}: provenance must be 'document' or 'attested'")


def test_document_entries_have_their_file(entries, notices_dir):
    for n in (e for e in entries if e["provenance"] == "document"):
        assert (notices_dir / n["document"]).exists(), (
            f"{n['tax_year']}: {n['document']} missing")


def test_document_hashes_match(entries, notices_dir):
    """A notice that changed on disk is no longer the notice we read."""
    for n in (e for e in entries if e["provenance"] == "document"):
        path = notices_dir / n["document"]
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        assert actual == n["sha256"], f"{n['tax_year']}: {path} changed"


def test_attested_entries_name_someone_and_a_date(entries):
    """Someone's word is fine. An anonymous number is not."""
    for n in (e for e in entries if e["provenance"] == "attested"):
        assert n.get("attested_by"), f"{n['tax_year']}: attested by whom?"
        assert n.get("attested_on"), f"{n['tax_year']}: attested when?"


def test_every_entry_quotes_its_own_balance(entries):
    """Verbatim quote, so the basis never has to be re-derived."""
    for n in entries:
        assert f"{n['unused_balance_cad']:,}" in n["quote"], (
            f"{n['tax_year']}: quote does not contain its own balance")


def test_loss_origin_is_recorded(ledger):
    """The invented origin is dated and attributed independently of its balance."""
    origin = ledger["loss_origin"]
    assert origin["year"] == 2021
    assert origin["source"]
    assert origin["provenance"] in ("document", "attested")
    if origin["provenance"] == "attested":
        assert origin["attested_by"] and origin["attested_on"]
    assert origin["quote"]


def test_bank_read_equals_the_governing_documented_entry(entries, cfg):
    """What this tool prices with is what the newest FILED notice states.
    Attested balances are recorded in the ledger and do not govern
    ."""
    documented = [e for e in entries if e["provenance"] == "document"]
    assert documented, "no document-backed entry; nothing can set the bank"
    governing = max(documented, key=lambda n: n["tax_year"])
    assert cfg.canada_net_capital_loss_cad == Decimal(
        str(governing["unused_balance_cad"])), (
        f"this tool reads {cfg.canada_net_capital_loss_cad:,} from "
        f"household.yaml; the governing notice ({governing['tax_year']}) "
        f"says {governing['unused_balance_cad']:,}")
