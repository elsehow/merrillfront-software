//! Exercise the real single-report importer/native bridge on synthetic facts.
use std::{path::Path, process::Command};

#[test]
fn verified_flex_purchase_inventory_uses_native_reconciliation() {
    let dir = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let output = Command::new("python3")
        .current_dir(dir.path())
        .env("PYTHONPATH", root.join("tools/facts"))
        .args([
            "-c",
            r#"
import copy, json, sys
from pathlib import Path
import xml.etree.ElementTree as ET
from flex_fixture import fixture
from flex import write_bundle
from acquisition_history import reconcile_bundle
xml = fixture()
sale = xml.find('.//Trade')
sale.attrib.update(conid='123', buySell='SELL', dateTime='20260201;103015')
closed = xml.find('.//Lot')
closed.attrib.update(conid='123', transactionID='tx-buy', openDateTime='20260102;143507',
    dateTime='20260201;103015', tradeDate='20260201')
wash = xml.find('.//WashSale')
wash.attrib.update(conid='123', whenRealized='20260201;103015', whenReopened='20260102;143507')
position = xml.find('.//OpenPosition')
position.attrib.update(conid='123', originatingTransactionID='tx-buy',
    originatingOrderID='order-buy', openDateTime='20260102')
buy = copy.deepcopy(xml.find('.//Trade'))
buy.attrib.update(tradeID='execution-buy', transactionID='tx-buy', ibOrderID='order-buy',
    conid='123', tradeDate='20260102', dateTime='20260102;143507', quantity='12.125', openCloseIndicator='O',
    buySell='BUY', fifoPnlRealized='0', cost='1091.25', proceeds='-1091.25')
xml.find('.//Trades').append(buy)
ET.ElementTree(xml).write('source.xml', encoding='utf-8')
manifest = write_bundle(Path('source.xml'), Path('bundle'))
before = {p.name:p.read_bytes() for p in manifest.parent.iterdir()}
plan = Path('plan.yaml')
plan.write_text('''evaluation_date: 2026-10-05
members: [{name: alice, birth_year: 1980, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: bundle/2026-10-02.positions.csv}]
expenses: {essential: [], flexible: []}
''')
result = reconcile_bundle(manifest, Path(sys.argv[1]), plan=plan)
assert before == {p.name:p.read_bytes() for p in manifest.parent.iterdir()}
assert result['source_bundle_reverified'] is True
assert result['tax_eligibility_evaluated'] is False
assert result['execution_authority'] is False
assert len(result['engine_sha256']) == 64
inventory = result['inventory']
assert len(inventory['purchases']) == 1
assert inventory['purchases'][0]['original_quantity'] == '12.125'
assert inventory['purchases'][0]['linked_remaining_quantity'] == '10'
assert inventory['purchases'][0]['position_rows'] == [0]
assert inventory['purchases'][0]['reported_local_time'] == '14:35:07'
assert inventory['purchase_chronology'] == [dict(purchased_at='2026-01-02',
    reported_local_time='14:35:07', unordered_trade_ids=['execution-buy'])]
assert inventory['unresolved_positions'] == []
assert inventory['replacement_capacity'] is None
assert inventory['household_history_complete'] is False
assert inventory['adjustment_records'] == 2
closed = inventory['reported_closed_lots']
assert closed['unresolved'] == []
assert closed['observations'][0]['sale_trade_id'] == 'one'
assert closed['observations'][0]['purchase_trade_id'] == 'execution-buy'
assert closed['observations'][0]['shares'] == '2'
assert closed['sale_balances'][0]['status'] == 'balanced'
assert closed['purchase_balances'][0]['unexplained_quantity'] == '0.125'
assert closed['purchase_balances'][0]['status'] == 'unaccounted_quantity'
assert closed['replacement_capacity_established'] is False
assert closed['tax_eligibility_evaluated'] is False
evidence = inventory['reported_wash_adjustments']
assert evidence['unresolved'] == []
assert evidence['tax_eligibility_evaluated'] is False
assert evidence['replacement_capacity_established'] is False
assert len(evidence['observations']) == 1
wash = evidence['observations'][0]
assert wash['parent_trade_id'] == 'one'
assert wash['parent_role'] == 'loss_sale'
assert wash['replacement_timing'] == 'before_sale'
assert wash['shares'] == '1'
assert wash['reported_adjustment_usd'] == '20'
assert wash['possible_replacement_trade_ids'] == ['execution-buy']
assert inventory['cash_records'] == 3
bound = result['bound_opening']['book']
assert result['bound_opening']['plan_fingerprint'].startswith('sha256:')
assert bound['opening_date'] == '2026-10-05'
assert bound['observed_through'] == '2026-10-02'
assert bound['positions_sha256'] == result['source_positions_sha256']
assert bound['positions'][0]['position_row'] == 0
assert bound['positions'][0]['purchase_trade_id'] == 'execution-buy'
assert len(bound['unbound_lots']) == 1  # Broker cash is not a reported stock purchase.
"#,
            env!("CARGO_BIN_EXE_finplan"),
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
