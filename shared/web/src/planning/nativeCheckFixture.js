// Synthetic native observations for UI contract tests.
export function nativeReceipt(selected=['a']) {
  const q = {count:2, mean:75, p10:30, p50:75, p90:120};
  const cases = selected.map(life_id => ({life_id, paths:2,
    opening:{observed_paths:2, funded_paths:2, extra_after_scheduled_usd:q},
    goals:[{id:'travel', score:{...q, mean:.8}}], essential_shortfall_paths:0,
    months:[{year:2026,month:10,alive_paths:2,realized_flexible_usd:q}]}));
  return {kind:'conditional_check',schema_version:1,execution_authority:false,recommendation_eligible:false,
    selected,lives:selected.map(id=>({id,title:id})),paths_per_case:2,cad_usd:.75,as_of:'2026-10-05',
    source_receipts:{planned_spending:'planned',tpaw:'allowance'},
    alternatives:[{id:'planned_spending',cases},{id:'tpaw',cases:structuredClone(cases)}]};
}
