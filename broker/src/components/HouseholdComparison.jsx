import {useState} from 'preact/hooks';
import {useQuery,useQueryClient} from '@tanstack/react-query';
import {fetchJson} from '../queries/_fetch.js';
import {PlotlyChart} from './shared/PlotlyChart.jsx';
import {useThemeColors} from '../lib/theme.js';

/** @param {{activeTarget?: string, asOf?: string|null}} props */
export function HouseholdComparison({activeTarget='',asOf=null}) {
  const [requested,setRequested]=useState(false);
  const client=useQueryClient();
  const {C,PLOTLY_LAYOUT,PLOTLY_AXIS}=useThemeColors();
  /** @type {import('@tanstack/react-query').UseQueryResult<import('../types/generated/api').HouseholdComparisonResponse>} */
  const query=useQuery({queryKey:['household-comparison','household-search-v6','plan',activeTarget,asOf],
    queryFn:async()=>{
      const result=await fetchJson(`/api/optimizer/household-search?${new URLSearchParams({target:activeTarget,n_paths:'64',...(asOf?{as_of:asOf}:{})})}`,{method:'POST'});
      await client.invalidateQueries({queryKey:['rebalance']});
      return result;
    },
    enabled:requested && !!activeTarget, staleTime:0, refetchOnWindowFocus:false, refetchOnReconnect:false, retry:false});
  const result=query.data;
  if(!requested) return <div class="wealth-trajectory household-comparison"><button class="household-run" type="button" onClick={()=>setRequested(true)}>Find household recommendation</button><p>Exact-lot candidates · shared household lifetimes · existing household goals</p></div>;
  if(query.isFetching) return <p role="status">Building executable candidates and ranking them on shared household lifetimes… This can take a few minutes.</p>;
  if(query.isError) return <div role="alert"><p>{query.error.message}</p><button type="button" onClick={()=>query.refetch()}>Retry household evaluation</button></div>;
  if(!result) return null;
  const comparison=result.comparisons.plan_vs_baseline;
  if(result.recommendation?.authority!=='merrillfront-trade-recommend-v3' || !result.security_risk || !result.exposures || result.engine!=='merrillfront-household-score-v1' || !comparison || comparison.decision?.framework!=='household-improvement-first-v1' || comparison.provenance.status!=='verified' || comparison.n_common_seeds!==result.paths) return <p role="alert">Household comparison lacks a verified company-risk model, native recommendation or shared futures. Refresh the evaluation.</p>;
  const exposures=result.exposures?.candidates.plan;
  const changes=exposures?.changes.slice(0,8) || [];
  const money=value=>new Intl.NumberFormat('en-US',{style:'currency',currency:'USD',maximumFractionDigits:0}).format(value);
  const trace={type:'scatter',mode:'markers',name:'Recommended plan',
    x:comparison.goals.map(g=>100*g.delta), y:comparison.goals.map((g,j)=>j),
    error_x:{type:'data',array:comparison.goals.map(g=>100*g.ci95),visible:true,color:C.green,thickness:1.5,width:4},
    marker:{color:C.green,size:9},
    customdata:comparison.goals.map(g=>[g.id.replaceAll('_',' '),g.consequence]),
    hovertemplate:'Recommended plan<br>%{customdata[0]}: %{x:+.3f} pp<br>%{customdata[1]}<extra></extra>'};
  return <div class="wealth-trajectory household-comparison">
    <p><a href="http://127.0.0.1:5173/optimize">Open this recommendation in Merrillfront Optimize</a></p>
    {result.search && <>
      <p>The feasible rebalance meets the allocation mandate. Additional harvesting and consolidation need supported household evidence.</p>
      <div class="drift-cone-header"><span class="drift-cone-label">{result.search.selection_eligible?'Household improvement confirmed':'Use the feasible rebalance'}</span><span class="drift-cone-sub">{result.search.proposals.candidates.length} feasible candidates · 3 risk sensitivities</span></div>
      <p>{result.search.explanation}</p>
      <details class="wealth-model-assumptions"><summary>Consolidation evidence and limits</summary>
        <table><thead><tr><th>Tested proposal</th><th>Losses realized</th><th>Trading fees</th><th>Lifetime resource value</th></tr></thead><tbody>
          {result.search.proposals.candidates.map(c=><tr key={c.id}><td>{c.id==='baseline'?'Feasible rebalance':c.id==='reference'?'Tax-aware challenger':c.id.replaceAll('_',' ')}</td><td>{money(c.losses_harvested_usd)}</td><td>{money(c.fees_usd)}</td><td>{c.id==='baseline'?'Baseline':result.search.resource_comparisons?.[c.id]?money(result.search.resource_comparisons[c.id].delta_ce_usd):'Unresolved'}</td></tr>)}
        </tbody></table>
        <p>Exploratory lifetime resource estimates include discounted spending and the after-tax estate. Selection requires protected goals, matched security exposure, and independent confirmation. This is not cash compensation today.</p>
        <p>Matched asset-class dollars within whole-share tolerances. Configured cash minimum: {money(result.search.proposals.configured_cash_minimum_usd)}. The tax-aware basket competes against a minimum-turnover rebalance; the configured cash policy is preserved. Taxes, loss-bank use and turnover costs are included.</p>
        <ul>{result.search.blockers.map(b=><li key={b}>{b}</li>)}</ul>
        {result.search.proposals.excluded.map(c=><p key={c.id}>Excluded {c.id.replaceAll('_',' ')}: {c.reason}</p>)}
        <p>{result.search.search_scope}</p>
      </details>
    </>}
    {result.exposures?.warnings.length>0 && <div role="alert">{result.exposures.warnings.map(w=><p key={w}>{w}</p>)}</div>}
    {exposures && <>
      <div class="drift-cone-header"><span class="drift-cone-label">What the current plan changes</span><span class="drift-cone-sub">{exposures.positions_before} → {exposures.positions_after} securities · {money(exposures.fees_usd)} trading fees</span></div>
      <PlotlyChart data={[
        {type:'bar',orientation:'h',name:'Before trades',y:changes.map(c=>c.name),x:changes.map(c=>c.before_usd),marker:{color:C.fgMuted}},
        {type:'bar',orientation:'h',name:'After trades',y:changes.map(c=>c.name),x:changes.map(c=>c.after_usd),marker:{color:C.green}}
      ]} layout={{...PLOTLY_LAYOUT,barmode:'group',height:420,margin:{l:190,r:30,t:35,b:65},
        xaxis:{...PLOTLY_AXIS,title:{text:'Household company exposure · USD'},tickprefix:'$'},
        yaxis:{...PLOTLY_AXIS,autorange:'reversed',tickvals:changes.map(c=>c.name),ticktext:changes.map(c=>c.name.length>26?c.name.slice(0,25)+'…':c.name)},legend:{orientation:'h',y:1.15}}}/>
      <p>Largest company exposure changes, including shares held through ETFs and assumed VT in other accounts. Unmapped equity: {money(exposures.unresolved_before_usd)} → {money(exposures.unresolved_after_usd)}.</p>
    </>}
    <div class="drift-cone-header"><span class="drift-cone-label">Goal diagnostics · recommended plan versus feasible rebalance</span><span class="drift-cone-sub">{result.paths} shared lifetimes · {result.as_of} · preliminary</span></div>
    <div role="img" aria-label="Change in household goal scores for the recommended plan versus feasible rebalance, with 95 percent paired Monte Carlo intervals.">
      <PlotlyChart data={[trace]} layout={{...PLOTLY_LAYOUT,height:Math.max(340,comparison.goals.length*30+100),
        margin:{l:170,r:30,t:35,b:85},showlegend:false,
        xaxis:{...PLOTLY_AXIS,title:{text:'Change in goal score · percentage points'},zeroline:true,zerolinecolor:C.fgMuted},
        yaxis:{...PLOTLY_AXIS,autorange:'reversed',showgrid:false,tickvals:comparison.goals.map((g,i)=>i),ticktext:comparison.goals.map(g=>g.id.replaceAll('_',' '))}}}/>
    </div>
    <p>Goal diagnostics do not select the recommendation; native lifetime resource value and protection checks do. Bars show simulation sampling uncertainty, not uncertainty in tax estimates or the model.</p>
    {result.tax_costs && <p>Opening tax estimate before credits: US {money(result.tax_costs.us_incremental_tax_usd)} · Canada C${Math.round(result.tax_costs.ca.reference.ca_incremental_tax_cad).toLocaleString()} (reference basis). Existing loss balances may be consumed even when current tax is zero.</p>}
    <p>Shared company shocks, native taxes and trading fees are included. No simplification bonus. Native household resource value ranks candidates, with goal and essentials protections. Additional risk-driven trades remain gated on calibration.</p>
    {result.security_risk && <p>Exploratory calibration · {(100*result.security_risk.measured_direct_fraction).toFixed(1)}% of direct-stock dollars have full histories · updated {result.security_risk.calibrated_on}. Goal intervals do not establish a dollar value for consolidation.</p>}
    <details class="wealth-model-assumptions"><summary>Household assumptions and receipt</summary>
      <p>Policy: {result.policy}. The plan and feasible baseline follow this same policy afterward. These are lifetime goal scores, not ten-year dollar forecasts.</p>
      <ul>{result.limitations.map(text=><li key={text}>{text}</li>)}</ul>
      <p>Short or missing histories: {result.security_risk?.prior_symbols.join(', ') || 'none'}. These use an estimated residual-risk distribution.</p>
      <p>Engine {result.receipt.executable_sha256}<br/>Inputs {result.receipt.household_inputs_sha256}<br/>Futures {result.receipt.seed_digest}</p>
    </details>
    <button class="household-run" type="button" onClick={()=>query.refetch()}>Refresh household recommendation</button>
  </div>;
}
