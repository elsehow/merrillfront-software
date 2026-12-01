// rollupTotals adapted from Merrillfront web/src/spending.ts (fff71394).
// Categories follow the saved mapping; manual entries keep their assignment.
export function rollupTotals(categories, manual, mapping) {
  let essential = 0, unmodeled = 0, excluded = 0;
  const goals = new Map();
  const add = (a, amount) => {
    if (a == null) excluded += amount;
    else if (a === 'essential') essential += amount;
    else if (a === 'unmodeled') unmodeled += amount;
    else if ('goal' in a) goals.set(a.goal, (goals.get(a.goal) ?? 0) + amount);
    else excluded += amount;
  };
  for (const c of categories) add(mapping[c.name] ?? null, c.ttm_usd);
  for (const m of manual) add(m.assignment, m.ttm_usd);
  return {essential_usd: essential, unmodeled_usd: unmodeled, excluded_usd: excluded,
    goals: [...goals].map(([id, ttm_usd]) => ({id, ttm_usd}))};
}
export function flattenGoals(nodes = []) {
  return nodes.flatMap(n => n.kind === 'group' ? flattenGoals(n.children) : [n]);
}
export function assignmentKey(a) {
  return a == null ? 'excluded' : typeof a === 'string' ? a : 'goal' in a ? `goal:${a.goal}` : `income:${a.income}`;
}
export function assignmentFromKey(key) {
  if (key === 'excluded') return null;
  if (key.startsWith('goal:')) return {goal: key.slice(5)};
  if (key.startsWith('income:')) return {income: key.slice(7)};
  return key;
}
export function spendingSummary(obs, mapping, goals) {
  const totals = rollupTotals(obs.categories, obs.manual, mapping);
  const oneTimeIds = new Set(goals.filter(g => g.start_year != null && g.start_year === g.end_year).map(g => g.id));
  const oneTimeAnnualized = totals.goals.filter(g => oneTimeIds.has(g.id)).reduce((s,g) => s + g.ttm_usd, 0);
  const [sy, sm] = obs.window_start.split('-').map(Number);
  const [ey, em] = obs.window_end.split('-').map(Number);
  const months = (ey - sy) * 12 + em - sm + 1;
  const included = totals.essential_usd + totals.unmodeled_usd + totals.goals.reduce((s,g) => s + g.ttm_usd, 0);
  return {...totals, essentialMonthlyUsd: totals.essential_usd/12,
    discretionaryMonthlyUsd: (totals.goals.reduce((s,g) => s+g.ttm_usd,0)-oneTimeAnnualized)/12,
    unmodeledMonthlyUsd: totals.unmodeled_usd/12,
    recurringMonthlyUsd: (included - oneTimeAnnualized) / 12,
    oneTimeActualUsd: oneTimeAnnualized * months / 12, months,
    manualMonthlyUsd: obs.manual.reduce((s,m) => s + m.ttm_usd, 0) / 12};
}
export function selectedIds(years, homes, kids) {
  return [...years].sort().flatMap(year => [...homes].sort().flatMap(home => [...kids].sort().map(n => `work${year}${home}kids${n}`)));
}
export function receiptMatches(value, selected) {
  const same = ids => Array.isArray(ids) && JSON.stringify([...ids].sort()) === JSON.stringify([...selected].sort());
  if(value?.kind==='conditional_check') return value.schema_version===1 && value.execution_authority===false &&
    value.recommendation_eligible===false && Number.isInteger(value.paths_per_case) && value.paths_per_case>=2 &&
    Number.isFinite(value.cad_usd) && value.cad_usd>0 && same(value.selected) && same(value.lives?.map(l=>l.id)) &&
    Array.isArray(value.alternatives) && value.alternatives.length===2 &&
    ['planned_spending','tpaw'].every(id=>same(value.alternatives.find(a=>a.id===id)?.cases?.map(c=>c.life_id)));
  return false;
}
