// Life-path structure and projections of the shared native recommendation.
// Allocation selection belongs to the native optimizer, never the browser.

/** Build the display from the same declared policy tree the native search uses. */
export function buildTree(plan) {
  if (!plan?.forks?.root || !plan.lives) throw new Error('Missing declared policy tree');
  const declarations=plan.forks, ids=Object.keys(plan.lives), seen=new Set();
  if (declarations.root.parent!==null || JSON.stringify([...declarations.root.lives].sort())!==JSON.stringify(ids.sort())) throw new Error('Incomplete root');
  const leaves=[], forks={};
  function walk(id,parent=null) {
    if(seen.has(id))throw new Error('Cyclic policy tree'); seen.add(id);
    const raw=declarations[id], display=plan.presentation?.forks?.[id] || {};
    if(!raw || !Number.isInteger(raw.year) || !Array.isArray(raw.lives) || !raw.lives.length || new Set(raw.lives).size!==raw.lives.length || raw.lives.some(l=>!plan.lives[l]))throw new Error('Invalid policy fork');
    if(parent && (raw.year<=parent.year || raw.lives.some(l=>!declarations[parent.fork].lives.includes(l))))throw new Error('Invalid fork ancestry');
    const node={fork:id,year:raw.year,parent,label:display.label || id,question:display.question || '',when:display.when || `January ${raw.year}`,kids:[],leaves:[]};
    node.trail=parent?.trail ? `${parent.trail}, then ${node.label}` : node.label;
    forks[id]=node;
    const covered=new Set();
    for(const [childId,child] of Object.entries(declarations).filter(([,f])=>f.parent===id)) {
      for(const life of child.lives) {if(covered.has(life))throw new Error('Overlapping branches');covered.add(life);}
      const next=walk(childId,node);node.kids.push([next.label,next]);node.leaves.push(...next.leaves);
    }
    for(const life of raw.lives.filter(l=>!covered.has(l))) {
      const label=plan.presentation?.lives?.[life]?.label || plan.lives[life].title || life;
      const next={leaf:life,parent:node,label,trail:`${node.trail}, then ${label}`,row:leaves.length};next.leaves=[next];
      leaves.push(next);node.leaves.push(next);node.kids.push([label,next]);
    }
    return node;
  }
  const root=walk('root');
  if(seen.size!==Object.keys(declarations).length || leaves.length!==ids.length || new Set(leaves.map(l=>l.leaf)).size!==ids.length)throw new Error('Disconnected or duplicated life paths');
  return {root,forks,leaves};
}

export function describe(id,plan) {
  return plan?.presentation?.lives?.[id]?.description || plan?.lives?.[id]?.title || id;
}

export function planMatches(plan) {
  try {
    const tree=buildTree(plan);
    return plan.kind==='conditional_fork_inputs' && plan.worlds_generated===0 &&
      plan.recommendation_eligible===false && plan.schema_version===1 &&
      tree.leaves.every(l=>Number.isFinite(plan.lives[l.leaf]?.forecast_budget?.extra_monthly_usd));
  } catch {return false;}
}

/** Selection remains available while the shared optimizer has no publication. */
export function pendingPlan(plan, removed=new Set(), tree=buildTree(plan)) {
  return {kind:'native_pending_plan',forks:Object.fromEntries(Object.keys(tree.forks).map(id=>[id,null])),
    out:Object.fromEntries(selectedLives(plan,removed,tree).map(id=>[id,{ess:null,goal:null,detail:null}]))};
}

/** The shared stretches a life passes through, as the study box expects them. */
export function chainFor(plan, solved, lifeId, tree = buildTree(plan)) {
  const node = tree.leaves.find(l => l.leaf === lifeId);
  const chain = [];
  for (let f = node?.parent; f; f = f.parent) {
    const choice = solved.forks[f.fork];
    if (!choice) return null;
    chain.unshift({life: plan.forks[f.fork].source, until_year: f.year, held_stock: choice.share / 100});
  }
  return node ? chain : null;
}

/** Selected lives, tightest first: least room after scheduled costs today. */
export function selectedLives(plan, removed = new Set(), tree = buildTree(plan)) {
  const room=id=>plan.lives[id].forecast_budget.extra_monthly_usd;
  return tree.leaves.map(l => l.leaf).filter(id => !removed.has(id))
    .sort((a, b) => room(a) - room(b) || a.localeCompare(b));
}

/** Read the shared receipt; a browser must not choose a different continuation. */
export function publishedPolicy(plan, selected, target) {
  if (!target?.recommendation_id) return null;
  const policy=target.conditional_policy, projection=target.policy_projection;
  const sameLives=value=>Array.isArray(value) && JSON.stringify([...value].sort())===JSON.stringify([...selected].sort());
  if (!policy || !projection || policy.status!=='complete' ||
      target.context_id!==plan.context_id || policy.context_id!==plan.context_id || projection.context_id!==plan.context_id ||
      !sameLives(target.selected) || !sameLives(policy.selected) || !sameLives(projection.selected) ||
      projection.policy_id!==policy.policy_id || projection.forks?.root?.share!==target.household_stock_percent ||
      !sameLives(Object.keys(policy.chains || {})) || !sameLives(Object.keys(projection.out || {}))) {
    return {error:'The shared recommendation does not match this Plan. Refresh before continuing.'};
  }
  return {policy,solved:projection};
}

/** What to hold now, and each later fork where the share changes. */
export function recommendation(solved, tree) {
  const now = solved.forks.root;
  if (!now) return null;
  const changes = Object.values(tree.forks)
    .filter(node => node.parent && solved.forks[node.fork]?.changed)
    .map(node => ({fork: node.fork, from: node.parent.year, trail: node.trail, share: solved.forks[node.fork].share, previous: solved.forks[node.fork].previous}));
  return {share: now.share, changed: now.changed, previous: now.previous, forced: now.forced, changes};
}
