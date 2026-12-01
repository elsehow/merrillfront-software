import {useEffect,useRef,useState} from 'react';
import './trades.css';
import TradeFlow from './TradeFlow.jsx';
import JointRecommendation from './JointRecommendation.jsx';

const FRAMEWORK='household-improvement-first-v1';
const usd=n=>new Intl.NumberFormat('en-US',{style:'currency',currency:'USD',maximumFractionDigits:0}).format(n);
async function request(path,method='GET',allocationId,recommendationId) {
  const r=await fetch(`/api/planning/trades${path}${allocationId?`?allocation_id=${encodeURIComponent(allocationId)}`:""}`,{method});
  const data=await r.json();
  if(!r.ok) throw new Error(data.error || 'Household recommendation is unavailable.');
  if(data.status==='not_evaluated') return null;
  if(allocationId && data.allocation_id!==allocationId) throw new Error('The recommendation does not match the current Plan allocation. Refresh it.');
  if(recommendationId && (data.kind!=='household_joint_recommendation_view' || data.publication?.content_sha256!==recommendationId))
    throw new Error('The trades do not match the shared Plan and Check recommendation. Refresh it.');
  if(data.kind==='household_joint_recommendation_view') {
    const p=data.publication;
    if(data.schema_version!==1 || p?.kind!=='household_joint_recommendation' ||
        typeof p.content_sha256!=='string' || !p.content_sha256 || typeof p.context_id!=='string' ||
        p.recommendation_eligible!==true || p.execution_authority!==false ||
        p.target?.allocation_id!==data.allocation_id || p.policy?.status!=='complete' ||
        !p.candidate?.id || !Number.isFinite(p.candidate.fees_usd) || !data.review?.plan_id ||
        !Array.isArray(data.review.export_blockers) || !data.flow?.recommendation?.mandate ||
        data.review?.household_recommendation_id!==p.content_sha256 || data.review?.source_revision!==p.context_id ||
        JSON.stringify(data.flow?.recommendation?.selected_candidate)!==JSON.stringify(p.candidate) ||
        JSON.stringify(data.flow?.broker_review)!==JSON.stringify(data.broker_review) ||
        JSON.stringify(data.broker_review)!==JSON.stringify(p.broker_review))
      throw new Error('The recommendation lacks a matching shared publication and broker review.');
    return data;
  }
  if(data.recommendation?.authority!=='merrillfront-trade-recommend-v3' || data.search?.objective!=='household-resource-ce-v1' || data.comparisons?.plan_vs_baseline?.decision?.framework!==FRAMEWORK || data.comparisons.plan_vs_baseline.candidate_a!==data.recommendation.baseline_id || data.comparisons.plan_vs_baseline.candidate_b!==data.recommendation.selected_candidate?.id)
    throw new Error('The recommendation lacks native household evidence. Refresh it.');
  return data;
}

export default function TradeRecommendation({allocationId,allocationRequired=false,recommendationId,onRefresh}) {
  return <TradeRecommendationState key={JSON.stringify([allocationId ?? null,allocationRequired,recommendationId ?? null])}
    allocationId={allocationId} allocationRequired={allocationRequired} recommendationId={recommendationId} onRefresh={onRefresh}/>;
}

function TradeRecommendationState({allocationId,allocationRequired,recommendationId,onRefresh}) {
  const connected=!allocationRequired || !!allocationId;
  const [data,setData]=useState(null),[error,setError]=useState(''),[busy,setBusy]=useState(false),[loaded,setLoaded]=useState(false);
  const generation=useRef(0), pending=useRef(false);
  useEffect(()=>{
    let live=true;
    if(!connected) return;
    const load=()=>{
      if(pending.current) return;
      const current=++generation.current;
      const active=()=>live && current===generation.current;
      request('','GET',allocationId,recommendationId).then(d=>{if(active()){setData(d);setError('');}},e=>{if(active()){setData(null);setError(e.message);}}).finally(()=>{if(active())setLoaded(true);});
    };
    load();
    window.addEventListener('focus',load);
    return()=>{live=false;window.removeEventListener('focus',load);};
  },[allocationId,connected,recommendationId]);
  async function run() {
    if(onRefresh)return onRefresh();
    generation.current++;pending.current=true;
    setBusy(true);setError('');setData(null);
    try {setData(await request('/recommend','POST',allocationId,recommendationId));window.dispatchEvent(new Event('merrillfront:recommendation'));}
    catch(e){setError(e.message);}
    finally{pending.current=false;setBusy(false);setLoaded(true);}
  }
  if(connected && data?.kind==='household_joint_recommendation_view') return <JointRecommendation data={data} onRefresh={run}/>;
  const comparison=data?.comparisons.plan_vs_baseline;
  const conclusion=data && (data.search.selection_eligible ? {title:'Household benefit supported',explanation:'Independent lifetimes support higher lifetime resource value; sampled essentials and goals are protected.'} : {title:'Required rebalance only',explanation:'No eligible challenger passed the household value and protection checks.'});
  const proposal=data?.search.proposals.candidates.find(c=>c.id===data.recommendation.selected_candidate.id);
  const exposure=data?.exposures.candidates.plan;
  const review=data?.review;
  const params=new URLSearchParams({plan_id:review?.plan_id || '',...(allocationId?{allocation_id:allocationId}:{})});
  if(!connected) return null;
  return <section className="trade-recommendation" aria-label="Household trade study">
    <div className="trade-heading"><div><span className="allocation-kicker">IBKR · USD</span><h2>Trades in this lifetime study</h2></div>
      <button disabled={busy || !loaded} onClick={run}>{busy?'Evaluating…':data?'Refresh study':'Run lifetime study'}</button></div>
    {busy && <p role="status">Building exact-lot proposals and comparing shared household lifetimes. This can take a few minutes.</p>}
    {!loaded && <p role="status">Checking the current recommendation…</p>}
    {error && <p className="trade-warning" role="alert">{error}</p>}
    {data && <>
      <TradeFlow data={data}/>
      {review?.export_blockers.length>0 && <span className="trade-draft">Draft · export blocked</span>}
      <details className="trade-reason"><summary>Why these trades?</summary>
        <div className="trade-outcome"><h3>{conclusion.title}</h3><p>{conclusion.explanation}</p></div>
        <div className="trade-metrics">
          <div><strong>{usd(proposal.losses_harvested_usd)}</strong><span>losses realized · not tax savings</span></div>
          <div><strong>{exposure.positions_before} → {exposure.positions_after}</strong><span>securities in this account</span></div>
        </div>
        <ResourceValues search={data.search}/>
        <p className="trade-caption">{data.paths} shared lifetimes · {data.as_of} · Model and tax-input uncertainty are additional.</p>
        <p>{data.search.explanation}</p>
        <p>Lifetime value combines discounted spending and the after-tax estate, with the model’s existing risk aversion. It is not cash compensation today. Goal protections apply to sampled lifetimes.</p>
        <details><summary>Goal measurements</summary><GoalChanges comparison={comparison}/></details>
        <ExposureChanges changes={exposure.changes.slice(0,6)}/>
        <h4>Assumptions and limits</h4>
        <ul>{[...data.search.blockers,...data.exposures.warnings,...data.limitations].map((x,i)=><li key={i}>{x}</li>)}</ul>
        <p>Continuation: {data.recommendation.continuation.policy}. The same subsequent policy runs for every candidate; recurring brokerage harvesting is not modeled.</p>
        <p className="trade-receipt">Recommendation {data.recommendation.recommendation_id}<br/>Snapshot {data.recommendation.source_revision}</p>
      </details>
      <details><summary>Exact trades in the study</summary>
        <p>Estimated cash afterward: {usd(data.broker_review.cash_after_usd)}. Required minimum: {usd(data.recommendation.mandate.cash_minimum_usd)}.</p>
        <table><thead><tr><th>Trade</th><th>Security</th><th>Shares</th><th>US gain / loss</th></tr></thead><tbody>
          {data.broker_review.sells.map((s,i)=><tr key={`s${i}`}><td>Sell · lot {s.lot+1}</td><td>{s.symbol}</td><td>{s.quantity}</td><td>{usd(s.gain_usd)}</td></tr>)}
          {data.broker_review.buys.map((b,i)=><tr key={`b${i}`}><td>Buy</td><td>{b.symbol}</td><td>{b.quantity}</td><td>—</td></tr>)}
        </tbody></table>
        {review?.export_blockers.length>0 && <div className="trade-warning" role="alert"><strong>Export issues</strong><ul>{review.export_blockers.map(x=><li key={x}>{x}</li>)}</ul></div>}
        {review && <div className="trade-downloads"><a href={`/api/planning/trades/review?${params}`}>Download review + lots</a>
        </div>}
        <p>Open Rebalance to review the current trading plan.</p>
      </details>

    </>}
  </section>;
}

const candidateName=id=>{
  const lot=id?.match(/^lot_(initial|refine)_(\d+)_(.*)$/);
  if(lot) return `${lot[1]==='refine'?'Refined':'Alternate'} lots ${lot[2]}`;
  return id==='baseline'?'Feasible rebalance':id==='reference'?'Tax-aware challenger':id==='hold'?'No opening trades':(id || 'Candidate').replaceAll('_',' ');
};
const goalName=id=>(id || 'household goals').replaceAll('_',' ');
const pp=n=>`${n>0?'+':''}${(100*n).toFixed(3)} pp`;

function goalEvidence(comparison) {
  return comparison.goals.map(g=>({...g,...comparison.decision.goals.find(d=>d.goal===g.id)}));
}

export function GoalChanges({comparison}) {
  const all=goalEvidence(comparison);
  const goals=all.filter(g=>!g.unchanged_on_sample);
  const unchanged=all.length-goals.length;
  const max=Math.max(0.001,...goals.map(g=>Math.abs(g.delta)+g.ci95));
  const x=v=>510+250*v/max;
  return <div className="trade-chart trade-benefit-chart">
    <h3>These trades versus the feasible rebalance</h3>
    {goals.length>0 && <p className="trade-chart-key">Dots show estimated mean changes in goal scores; lines show approximate 95% uncertainty intervals.</p>}
    {goals.length>0?<svg viewBox={`0 0 820 ${goals.length*40+65}`} role="img" aria-label="Household goal changes for the proposed trades versus the feasible rebalance">
      <line x1="510" x2="510" y1="0" y2={goals.length*40+6} className="trade-zero"/>
      {goals.map((g,i)=><g key={g.id} transform={`translate(0,${i*40+20})`}>
        <text x="0" y="5">{goalName(g.id)}</text>
        <line x1={x(g.delta-g.ci95)} x2={x(g.delta+g.ci95)} y1="0" y2="0" className="trade-interval"/>
        <circle cx={x(g.delta)} cy="0" r="4" className="trade-dot"><title>{g.consequence} · {pp(g.delta)}</title></circle>
      </g>)}
      <text x="260" y={goals.length*40+40} textAnchor="middle">−{(100*max).toFixed(2)} pp</text>
      <text x="510" y={goals.length*40+40} textAnchor="middle">No change</text>
      <text x="760" y={goals.length*40+40} textAnchor="middle">+{(100*max).toFixed(2)} pp</text>
    </svg>:comparison.decision.reason!=='structural_equality' && <p>No goal changes were observed in these sampled lifetimes.</p>}
    {comparison.decision.reason==='structural_equality' && <p className="trade-chart-key">Identical opening actions, household state and continuation policy establish equal modeled consequences.</p>}
    {unchanged>0 && comparison.decision.reason!=='structural_equality' && <p className="trade-chart-key">{unchanged} goals unchanged on sampled paths; this does not establish that they cannot worsen.</p>}
  </div>;
}


function ExposureChanges({changes}) {
  const max=Math.max(1,...changes.flatMap(c=>[c.before_usd,c.after_usd]));
  return <div className="trade-chart"><h3>Company exposure across all accounts</h3><p className="trade-caption">Largest changes · gray before, green after · includes ETF holdings and assumed VT</p>
    {changes.map(c=><div className="trade-exposure-row" key={c.id}><span>{c.name}</span><div>
      <i style={{width:`${100*c.before_usd/max}%`}}/><b style={{width:`${100*c.after_usd/max}%`}}/>
    </div><span>{usd(c.before_usd)} → {usd(c.after_usd)}</span></div>)}
  </div>;
}

export function ResourceValues({search}) {
  const values=search.resource_comparisons || {};
  const entries=Object.entries(values).filter(([id])=>id!=='baseline');
  const extent=Math.max(1,...entries.flatMap(([,v])=>[Math.abs(v.interval_low_usd),Math.abs(v.interval_high_usd),Math.abs(v.delta_ce_usd)]));
  const x=n=>440+230*n/extent;
  return <div className="trade-resource-chart">
    <h4>Lifetime resource value · versus rebalance</h4>
    <svg viewBox={`0 0 950 ${entries.length*50+60}`} role="img" aria-label="Lifetime resource value of candidate trades versus the feasible rebalance">
      <line x1={x(0)} x2={x(0)} y1="0" y2={entries.length*50} className="trade-zero"/>
      {entries.map(([id,v],i)=><g key={id} transform={`translate(0,${i*50+20})`}>
        <text x="0" y="0">{candidateName(id)}</text>
        <line x1={x(v.interval_low_usd)} x2={x(v.interval_high_usd)} y1="0" y2="0" stroke="currentColor" strokeWidth="2"/>
        <circle cx={x(v.delta_ce_usd)} cy="0" r="4" fill="currentColor"/>
        <text x="705" y="0">{usd(v.delta_ce_usd)}</text>
        <text x="0" y="17" fontSize="10">{!search.eligibility?.[id]?.same_security_book?'Company-risk evidence needed':!v.guardrails_passed?'Goal protection failed':id===search.recommended_id && search.selection_eligible?'Confirmed on independent lifetimes':v.supported_improvement?'Exploratory improvement':'Improvement unresolved'}</text>
      </g>)}
      <text x={x(-extent)} y={entries.length*50+35} textAnchor="middle">{usd(-extent)}</text>
      <text x={x(0)} y={entries.length*50+35} textAnchor="middle">No change</text>
      <text x={x(extent)} y={entries.length*50+35} textAnchor="middle">+{usd(extent)}</text>
    </svg>
    <p className="trade-caption">Exploratory estimates · family-adjusted approximate 95% intervals.</p>
    {search.validation?.resource_comparisons?.[search.recommended_id] && <p>Independent confirmation: {usd(search.validation.resource_comparisons[search.recommended_id].delta_ce_usd)} · interval {usd(search.validation.resource_comparisons[search.recommended_id].interval_low_usd)} to {usd(search.validation.resource_comparisons[search.recommended_id].interval_high_usd)}.</p>}
  </div>;
}
