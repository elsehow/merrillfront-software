import {Fragment} from 'react';
import {useState} from 'react';
import OutcomeDistribution from './OutcomeDistribution.jsx';
import {impactSummary} from './impact-model.js';
const cad = n => new Intl.NumberFormat('en-CA',{style:'currency',currency:'CAD',maximumFractionDigits:0}).format(n);
const number = n => new Intl.NumberFormat('en-US',{maximumFractionDigits:2}).format(n);
const percent = n => `${Math.round(n*100)}%`;
const range = (low, high, format) => format(low) === format(high) ? format(low) : `${format(low)}–${format(high)}`;
const bounds = values => [Math.min(...values), Math.max(...values)];
export const goalColor = p => !Number.isFinite(p) ? 'unknown' : p >= .9 ? 'green' : p >= .5 ? 'orange' : 'red';
const colorName = p => ({green:'Green',orange:'Yellow',red:'Red',unknown:'Not scored'})[goalColor(p)];
function Dot({probability}) { return <span className={`goal-dot ${goalColor(probability)}`} role="img" aria-label={colorName(probability)}/>; }

export function goalOutlook(cases) {
  const ids = [...new Set(cases.flatMap(c => c.goals.map(g => g.id)))];
  return ids.map(id => {
    const rows = cases.map(c => c.goals.find(g => g.id === id));
    const scored = rows.filter(g => g?.status === 'scored' && g.useful);
    const missing = rows.some(g => !g || g.status === 'not_scored');
    const first = scored[0] || rows.find(Boolean);
    const usable = !missing && scored.length;
    const pair = fn => scored.length ? bounds(scored.map(fn)) : [null,null];
    return {...first, start_year:scored.length ? Math.min(...scored.map(g => g.start_year)) : first?.start_year, end_year:scored.length ? Math.max(...scored.map(g => g.end_year)) : first?.end_year, rows:scored, status:missing ? 'not_scored' : scored.length ? 'scored' : 'not_applicable',
      probability:usable ? Math.min(...scored.map(g => g.useful.acceptable_probability)) : null,
      expected:pair(g => g.useful.expected), target:pair(g => g.useful.target),
      p10:pair(g => g.useful.range.p10), p90:pair(g => g.useful.range.p90),
      minimumProbability:pair(g => g.useful.acceptable_probability),
      completeProbability:pair(g => g.probability_complete),
      yearsBelow:pair(g => g.useful.below_minimum_years.p90),
      longestBelow:pair(g => g.useful.longest_below_minimum.p90),
      // Each difference already pairs the same plan and market path. Never
      // subtract the endpoints of independently summarized plan ranges.
      cost:scored.length && scored.every(g => g.useful.cost_vs_planned) ? pair(g => g.useful.cost_vs_planned.expected) : null,
      comparisons:scored.map(g=>g.useful.comparison),
      kind:first?.useful?.kind, definition:first?.useful?.definition};
  }).sort((a,b) => a.priority-b.priority);
}

function unit(kind) {
  return {trips_per_year:'trip equivalents/yr',years_per_child:'years/child',children:'college educations funded',monthly_usd:'/mo',annual_usd:'/yr',total_usd:'',years:'years'}[kind] || '';
}
function amount(kind, fx) { return kind?.endsWith('_usd') ? n => cad(n/fx) : number; }
function Native({values,kind,fx}) {
  if (!values || values[0] == null) return <>Not scored</>;
  return <>{range(...values,amount(kind,fx))} <span className="native-unit">{unit(kind)}</span></>;
}
export function costText(cost, kind, fx) {
  if (!cost) return 'Not compared';
  const format = amount(kind,fx);
  const largest = Math.max(Math.abs(cost[0]),Math.abs(cost[1]));
  // Zero is numerical equality, not rounding a small sacrifice away.
  if (largest < 1e-7) return 'No expected reduction';
  const monetary = kind.endsWith('_usd');
  const small = monetary ? largest/fx < 1 : largest < .01;
  if (cost[0] >= 0) return `${small ? (monetary ? '<$1' : '<0.01') : range(...cost,format)} ${monetary ? 'less' : 'fewer'} ${unit(kind)}`;
  if (cost[1] <= 0) return `${small ? (monetary ? '<$1' : '<0.01') : range(-cost[1],-cost[0],format)} more ${unit(kind)}`;
  return `${range(-cost[1],-cost[0],n => `${n < 0 ? '−' : '+'}${format(Math.abs(n))}`)} ${unit(kind)}`;
}

function Impact({comparisons,cost,kind,fx}) {
  const summary=impactSummary(comparisons);
  const event={children:'futures miss an additional college target',years_per_child:'futures lose covered child-years',years:'futures lose a fully funded year',total_usd:'futures face a larger funding shortfall'}[kind];
  const chance=n=>`${new Intl.NumberFormat('en-US',{maximumFractionDigits:1}).format(100*n)}%`;
  const frequency=summary.probability && range(...summary.probability,chance);
  const text=summary.mode==='missing' ? 'Impact not assessed' : summary.mode==='equivalent' ? 'Roughly the same' :
    summary.mode==='improvement' ? costText(cost,kind,fx) : summary.critical ?
      (summary.probability[1]===0 ? 'Too few paths to call it equivalent' : `${frequency} of ${event}`) :
      summary.smallMean ? `Small average; larger cuts in ${frequency} of futures` : costText(cost,kind,fx);
  const detail=summary.mode==='missing' ? '' : `${costText(cost,kind,fx)}. Larger reductions: ${frequency} of matching futures; sampling upper bound across plans ${chance(summary.upperProbability)}. Practical-equivalence margins are in the assumptions below. These bounds measure simulation sampling precision, not uncertainty in the financial model.`;
  return <><span className={`goal-dot ${summary.color}`} role="img" aria-label={({green:'Similar or better',orange:'Review the tradeoff',red:'Frequent larger losses',unknown:'Impact not assessed'})[summary.color]}/><span title={detail}>{text}</span></>;
}

function OutcomeCell({goal,fx,cost=false,expanded,toggle}) {
  if (!goal || goal.status !== 'scored') return <td className="native-outcome"><span className="muted" title={goal?.reason}>{goal?.status === 'not_applicable' ? 'Not in this plan' : 'Not scored'}</span></td>;
  return <td className="native-outcome"><button className="outcome-toggle" onClick={toggle} aria-expanded={expanded}><>{cost ? <Impact comparisons={goal.comparisons} cost={goal.cost} kind={goal.kind} fx={fx}/> : <><Dot probability={goal.probability}/><span><Native values={goal.expected} kind={goal.kind} fx={fx}/></span></>}</><span className="outcome-chevron" aria-hidden="true">{expanded ? '⌃' : '⌄'}</span></button></td>;
}

export default function GoalOutlook({result}) {
  const [expanded,setExpanded] = useState(new Set());
  const toggle = id => setExpanded(previous => {const next=new Set(previous); if (next.has(id)) next.delete(id); else next.add(id); return next;});
  const full = result?.alternatives?.find(a => a.id === 'tpaw')?.cases;
  const planned = result?.alternatives?.find(a => a.id === 'planned_spending')?.cases;
  if (result?.goal_reporting_version !== 7 || !full?.length || !planned?.length ||
      ![...full,...planned].every(c => Array.isArray(c.goals) && Array.isArray(c.gifts))) return null;
  const housingIds = new Set(result.lives.flatMap(l => (l.housing_schedule || []).flatMap(p => [`${p.phase}_own`, ...p.optional_upgrades.map((_,i) => `${p.phase}_grade_r${i+1}`), `${p.phase}_grade_r1`])));
  const goals = goalOutlook(planned).filter(g => !['child_gift_base','child_gift_stretch'].includes(g.id) && !housingIds.has(g.id));
  const allowanceGoals = goalOutlook(full);
  const fx = result.cad_usd;
  const essentialProbability = cases => Math.min(...cases.map(c => 1-c.essential_shortfall_probability));
  const essentialYears = bounds(planned.map(c => c.expected_essential_years_funded));
  const essentialCost = full.every(c => c.essential_years_cost_vs_planned) ? bounds(full.map(c => c.essential_years_cost_vs_planned.expected)) : null;
  function pairs(extract) {
    return planned.flatMap(p => {
      const f=full.find(c => c.life_id===p.life_id), life=result.lives.find(l => l.id===p.life_id);
      const left=extract(p),right=f && extract(f);
      return left?.histogram && right?.histogram ? [{id:p.life_id,label:`${life?.title || p.life_id} · ${life?.child_count || p.gifts.length} ${(life?.child_count || p.gifts.length)===1 ? 'child' : 'children'}`,planned:left,allowance:right,}] : [];
    });
  }
  const goalPairs=id => pairs(c => c.goals.find(g => g.id===id)?.useful);
  const essentialPairs=pairs(c => ({expected:c.expected_essential_years_funded,histogram:c.essential_years_histogram}));
  return <section className="goal-outlook" aria-label="Goal outlook">
    <div className="goal-outlook-heading"><h2>What would the extra spending cost us?</h2><span>{planned.length} selected {planned.length === 1 ? 'plan' : 'plans'} · {result.paths_per_case.toLocaleString()} matching paths per trajectory</span></div>
    <p className="goal-intro">Current trajectory follows your planned spending and invests unused room. The comparison spends the full allowance as it changes with markets.</p>
    <div className="goal-table-wrap"><table className="goal-table trajectory-table"><caption>Your goals, in useful units</caption><thead><tr><th>Goal</th><th>Current trajectory<small>Expected outcome</small></th><th>If we spend the allowance<small>Does the extra spending change this goal?</small></th></tr></thead><tbody>
      <tr><th scope="row">Essential living and housing costs<small>Scheduled costs throughout the plan</small></th><td className="native-outcome"><button className="outcome-toggle" onClick={() => toggle('essential')} aria-expanded={expanded.has('essential')}><Dot probability={essentialProbability(planned)}/><span>{range(...essentialYears,number)} years covered</span><span className="outcome-chevron" aria-hidden="true">{expanded.has('essential') ? '⌃' : '⌄'}</span></button></td><td className="native-outcome"><button className="outcome-toggle" onClick={() => toggle('essential')} aria-expanded={expanded.has('essential')}><Impact comparisons={full.map(c=>c.essential_comparison)} cost={essentialCost} kind="years" fx={fx}/><span className="outcome-chevron" aria-hidden="true">{expanded.has('essential') ? '⌃' : '⌄'}</span></button></td></tr>
      {expanded.has('essential') && <tr className="goal-distribution-row"><td colSpan="3"><OutcomeDistribution pairs={essentialPairs} format={number} unit="years covered" title="Essential living and housing"/></td></tr>}
      {goals.map(g => <Fragment key={g.id}><tr><th scope="row">{g.label}<small>{g.start_year == null ? 'Not evaluated separately' : g.start_year === g.end_year ? g.start_year : `${g.start_year}–${g.end_year}`}</small></th><OutcomeCell goal={g} fx={fx} expanded={expanded.has(g.id)} toggle={() => toggle(g.id)}/><OutcomeCell goal={allowanceGoals.find(a => a.id === g.id)} fx={fx} cost expanded={expanded.has(g.id)} toggle={() => toggle(g.id)}/></tr>
        {expanded.has(g.id) && <tr className="goal-distribution-row"><td colSpan="3"><OutcomeDistribution pairs={goalPairs(g.id)} format={amount(g.kind,fx)} unit={unit(g.kind)} title={g.label}/></td></tr>}
      </Fragment>)}
    </tbody></table></div>
    <p className="goal-footnote">Within this model, the right column tests the extra spending’s impact separately from the goal’s overall outlook. “Roughly the same” requires small average changes and uncommon larger losses for this life path. Open either column for the paired outcome bars.</p>
    <p className="goal-legend"><span>Current trajectory:</span><span><i className="goal-dot green"/>Green: minimum met in ≥90% of paths</span><span><i className="goal-dot orange"/>Yellow: 50–89%</span><span><i className="goal-dot red"/>Red: &lt;50%</span></p>
    <p className="goal-footnote">Impact colors: green = similar or better; yellow = review the tradeoff or uncertainty; red = larger losses are common.</p>
    <details className="goal-assumptions"><summary>Family costs, useful units and draft minimums</summary>
      <p>Practical-equivalence bands are draft judgments: 0.1 whole-family trips/year; the larger of C$100/month or 5% of planned lifestyle; the larger of C$500/year or 5% of annual travel. The paired mean’s 95% sampling interval must stay inside the band, and the upper bound on the chance of a loss over twice that size must be below 5%. Education and essentials use a stricter 1% bound on any loss of covered units; one-time funding uses the larger of C$500 or 1% of its target. These are per-goal checks, not a combined family safety probability. Simulation precision does not cover uncertain costs, taxes, returns or life events.</p>
      <p>All amounts are today’s Canadian dollars. International travel has priority over domestic travel. Trip equivalents represent a budget for the whole family, not a count of individual travellers or booked trips. The domestic estimate assumes two trips per year; international assumes one.</p>
      {goals.filter(g => g.status==='scored').map(g => <p key={g.id}><strong>{g.label}:</strong> {g.definition} Current trajectory meets the minimum in {range(...g.minimumProbability,percent)} of paths; spending the allowance in {range(...allowanceGoals.find(a => a.id===g.id).minimumProbability,percent)}.</p>)}
      <p>Essential living and housing tests at least 99% of scheduled costs in every modeled year. Gifts and homes are shown for each path on the Plan tab; the actual rent, purchase, mortgage and sale cashflows feed both spending trajectories.</p>
      <p>Travel and lifestyle minimums are working assumptions for discussion. Existing childcare, enrichment and college funding thresholds are retained. These colors do not assert a guarantee.</p>
      {[...new Set(result.lives.flatMap(l => l.family_spending_assumptions || []))].map(note => <p key={note}>{note}</p>)}
      <p>“Current trajectory” means your saved future spending schedule, including children, housing, education and gifts. It does not freeze today’s Lunch Money total. Planned flexible spending still reduces if the changing TPAW allowance cannot fund it; unused allowance stays invested and affects later spending and allocation.</p>
      <p>Both trajectories use the same taxes, life inputs, market draws and configured risk preference. Only market returns are random; income, lifespan and exchange rates follow their schedules. The allocation shown above is the initial full-allowance reference.</p>
    </details>
  </section>;
}
