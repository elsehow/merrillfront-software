// @vitest-environment jsdom
import {afterEach,expect,it,vi} from 'vitest';
import {cleanup,fireEvent,render,screen,waitFor} from '@testing-library/react';
import TradeRecommendation, {GoalChanges} from './TradeRecommendation.jsx';

const result={recommendation:{authority:'merrillfront-trade-recommend-v3',recommendation_id:'native-id',source_revision:'snapshot',
  selected_candidate:{id:'reference'},baseline_id:'baseline',mandate:{cash_minimum_usd:2000},continuation:{policy:'tpawg-with-housing'}},
  search:{objective:'household-resource-ce-v1',resource_comparisons:{reference:{delta_ce_usd:100,interval_low_usd:20,interval_high_usd:180,guardrails_passed:true,supported_improvement:true}},eligibility:{reference:{same_security_book:false}},status:'no_supported_advantage',explanation:'Retain the tax-aware reference.',blockers:['Calibration unresolved'],
    proposals:{candidates:[{id:'reference',losses_harvested_usd:2400,fees_usd:41}]}},
  comparisons:{plan_vs_baseline:{candidate_a:'baseline',candidate_b:'reference',
    decision:{framework:'household-improvement-first-v1',direction:0,reason:'unresolved',goals:[{goal:'family',delta:.001,ci95:.0005,improvement_lower:-.1,improvement_upper:.1,unchanged_on_sample:false}]},
    goals:[{id:'family',jnd:.03,delta:.001,ci95:.0005,consequence:'Small improvement'}]}},
  exposures:{candidates:{plan:{positions_before:268,positions_after:266,changes:[{id:'a',name:'Company A',before_usd:10000,after_usd:9000}]}},warnings:[]},
  broker_review:{cash_after_usd:2930,sells:[{lot:0,symbol:'LOSS',quantity:10,gain_usd:-2400,value_usd:1000}],buys:[{symbol:'VTI',quantity:2,price_usd:100}]},
  review:{plan_id:'review-id',export_blockers:[]},limitations:[],paths:64,as_of:'2026-10-05'};
afterEach(()=>{cleanup();vi.unstubAllGlobals();});
function jointResult(id='published') {
  const candidate={id:'reference',fees_usd:41};
  const publication={kind:'household_joint_recommendation',content_sha256:id,context_id:'context',
    recommendation_eligible:true,execution_authority:false,candidate,broker_review:result.broker_review,
    target:{allocation_id:'allocation'},policy:{status:'complete',policy_id:'shared-policy'}};
  return {kind:'household_joint_recommendation_view',schema_version:1,allocation_id:'allocation',publication,
    broker_review:result.broker_review,review:{...result.review,household_recommendation_id:id,source_revision:'context'},
    flow:{recommendation:{...result.recommendation,selected_candidate:candidate},broker_review:result.broker_review}};
}
it('renders the atomic publication and binds review downloads without a legacy decision',async()=>{
  const data=jointResult();
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>data})));
  render(<TradeRecommendation allocationId="allocation" allocationRequired recommendationId="published"/>);
  expect(await screen.findByRole('img',{name:/Proposed money flow/})).toBeTruthy();
  expect(screen.getByRole('link',{name:'Download review + lots'}).getAttribute('href')).toContain('allocation_id=allocation');
  expect(screen.getByRole('link',{name:'Download review + lots'}).getAttribute('href')).toContain('plan_id=review-id');
  expect(screen.getByText(/Policy shared-policy/)).toBeTruthy();
  expect(screen.queryByRole('link',{name:'Download sell instructions'})).toBeNull();
  expect(screen.queryByRole('link',{name:'Download buys'})).toBeNull();
});
it.each([jointResult('old'),{...result,allocation_id:'allocation'}])('rejects another recommendation even when its allocation matches',async data=>{
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>data})));
  render(<TradeRecommendation allocationId="allocation" allocationRequired recommendationId="published"/>);
  expect(await screen.findByRole('alert')).toHaveProperty('textContent',expect.stringContaining('shared Plan and Check recommendation'));
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
});
it('removes orders immediately when publication changes without changing the allocation',async()=>{
  let finish;
  vi.stubGlobal('fetch',vi.fn()
    .mockResolvedValueOnce({ok:true,json:async()=>jointResult('first')})
    .mockImplementationOnce(()=>new Promise(resolve=>{finish=resolve;})));
  const view=render(<TradeRecommendation allocationId="allocation" allocationRequired recommendationId="first"/>);
  await screen.findByRole('link',{name:'Download review + lots'});
  view.rerender(<TradeRecommendation allocationId="allocation" allocationRequired recommendationId="second"/>);
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
  await waitFor(()=>expect(fetch).toHaveBeenCalledTimes(2));
  // An old, internally consistent broker response still cannot be displayed.
  finish({ok:true,json:async()=>jointResult('first')});
  await screen.findByRole('alert');
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
});
it('rejects a broker review belonging to a different publication',async()=>{
  const data={kind:'household_joint_recommendation_view',schema_version:1,allocation_id:'allocation',
    publication:{kind:'household_joint_recommendation',content_sha256:'new',context_id:'context',
      recommendation_eligible:true,execution_authority:false,target:{allocation_id:'allocation'},policy:{status:'complete'}},
    review:{household_recommendation_id:'old',source_revision:'context'}};
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>data})));
  render(<TradeRecommendation allocationId="allocation"/>);
  expect(await screen.findByRole('alert')).toHaveProperty('textContent',expect.stringContaining('matching shared publication'));
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
});
it('uses the published exact recommendation and binds downloads to its review',async()=>{
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>result})));
  render(<TradeRecommendation/>);
  expect(await screen.findByText('$2,400')).toBeTruthy();
  expect(screen.getByText('losses realized · not tax savings')).toBeTruthy();
  expect(screen.getByRole('img',{name:/Proposed money flow/})).toBeTruthy();
  expect(screen.getByRole('link',{name:'Download review + lots'}).getAttribute('href')).toContain('plan_id=review-id');
  expect(screen.getByRole('heading',{name:'Required rebalance only',hidden:true})).toBeTruthy();
});
it('does not show stale results or order links after refresh fails',async()=>{
  let first=true;
  vi.stubGlobal('fetch',vi.fn(async()=>{const ok=first;first=false;return {ok,json:async()=>ok?result:{error:'Snapshot changed; rerun.'}};}));
  render(<TradeRecommendation/>);
  fireEvent.click(await screen.findByRole('button',{name:'Refresh study'}));
  expect(await screen.findByRole('alert')).toHaveProperty('textContent','Snapshot changed; rerun.');
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
});

it('delegates native refresh to the joint worker instead of posting a legacy search',async()=>{
  const refresh=vi.fn(),fetcher=vi.fn(async()=>({ok:true,json:async()=>result}));
  vi.stubGlobal('fetch',fetcher);
  render(<TradeRecommendation onRefresh={refresh}/>);
  fireEvent.click(await screen.findByRole('button',{name:'Refresh study'}));
  expect(refresh).toHaveBeenCalledTimes(1);
  expect(fetcher).toHaveBeenCalledTimes(1);
  expect(fetcher.mock.calls[0][1].method).toBe('GET');
});

it('removes the prior basket immediately when the allocation identity changes',async()=>{
  vi.stubGlobal('fetch',vi.fn(url=>url.includes('allocation_id=first')
    ? Promise.resolve({ok:true,json:async()=>({...result,allocation_id:'first'})})
    : new Promise(()=>{})));
  const view=render(<TradeRecommendation allocationId="first" allocationRequired/>);
  expect(await screen.findByRole('link',{name:'Download review + lots'})).toBeTruthy();
  view.rerender(<TradeRecommendation allocationId="second" allocationRequired/>);
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
  expect(screen.queryByText('$2,400')).toBeNull();
  await waitFor(()=>expect(fetch).toHaveBeenCalledTimes(2));
});
it('requires an explicit request to start simulations',async()=>{
  const fetcher=vi.fn(async()=>({ok:true,json:async()=>({status:'not_evaluated'})}));
  vi.stubGlobal('fetch',fetcher);render(<TradeRecommendation/>);
  await waitFor(()=>expect(screen.getByRole('button',{name:'Run lifetime study'}).disabled).toBe(false));
  expect(fetcher).toHaveBeenCalledTimes(1);
  expect(fetcher.mock.calls[0][1].method).toBe('GET');
});
it('shows input problems and withholds order links while keeping the review available',async()=>{
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>({...result,review:{plan_id:'review-id',export_blockers:['Quotes stale']}})})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('alert')).toHaveProperty('textContent',expect.stringContaining('Quotes stale'));
  expect(screen.queryByRole('link',{name:'Download sell instructions'})).toBeNull();
  expect(screen.getByRole('link',{name:'Download review + lots'})).toBeTruthy();
});

it('presents one comparison even when alternative candidates have favorable evidence',async()=>{
  const extra={...result.comparisons.plan_vs_baseline,candidate_a:'baseline',candidate_b:'extra_consolidation',
    decision:{...result.comparisons.plan_vs_baseline.decision,direction:1,reason:'supported_improvement'}};
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>({...result,comparisons:{...result.comparisons,extra_vs_reference:extra}})})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('heading',{name:'Required rebalance only',hidden:true})).toBeTruthy();
  expect(screen.getByRole('img',{name:/Proposed money flow/})).toBeTruthy();
  expect(screen.queryByRole('combobox')).toBeNull();
  expect(screen.queryByRole('button',{name:'Priority bands'})).toBeNull();
  expect(screen.queryByRole('button',{name:'Improvement evidence'})).toBeNull();
  expect(document.querySelectorAll('.trade-benefit-chart')).toHaveLength(1);
  const why=screen.getByText('Why these trades?').closest('details');
  expect(why.open).toBe(false);
  expect(screen.getByRole('img',{name:/Lifetime resource value/,hidden:true}).closest('details')).toBe(why);
  expect(screen.getByText('Company-risk evidence needed')).toBeTruthy();
});
it('shows the native conclusion, not a conclusion inferred from positive plotted means',async()=>{
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>result})));
  render(<TradeRecommendation/>);
  // Fixture mean and its descriptive CI are both positive; native rule is unresolved.
  expect(await screen.findByRole('heading',{name:'Required rebalance only',hidden:true})).toBeTruthy();
  expect(screen.queryByRole('heading',{name:'Household benefit supported'})).toBeNull();
});
it('does not call the retained plan beneficial when native goals favor no trades',async()=>{
  const worse=structuredClone(result);
  worse.comparisons.plan_vs_baseline.decision={...worse.comparisons.plan_vs_baseline.decision,direction:-1,reason:'goal_priority',decisive_goal:'family'};
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>worse})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('heading',{name:'Required rebalance only',hidden:true})).toBeTruthy();
  expect(screen.queryByRole('heading',{name:'Household benefit supported'})).toBeNull();
});
it('summarizes unchanged sampled goals without claiming they cannot worsen',()=>{
  const comparison=structuredClone(result.comparisons.plan_vs_baseline);
  comparison.decision.goals[0].unchanged_on_sample=true;
  comparison.decision.goals[0].both_saturated_on_sample=true;
  render(<GoalChanges comparison={comparison}/>);
  expect(screen.getByText(/does not establish that they cannot worsen/)).toBeTruthy();
  expect(screen.getByText('No goal changes were observed in these sampled lifetimes.')).toBeTruthy();
  expect(screen.queryByRole('img')).toBeNull();
});
it('refuses a mislabeled plan-versus-hold comparison',async()=>{
  const wrong=structuredClone(result);wrong.comparisons.plan_vs_baseline.candidate_a='extra_consolidation';
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>wrong})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('alert')).toHaveProperty('textContent',expect.stringContaining('lacks native household evidence'));
  expect(screen.queryByRole('img')).toBeNull();
});
it('rejects recommendations from the old decision framework',async()=>{
  const stale=structuredClone(result);delete stale.comparisons.plan_vs_baseline.decision;
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>stale})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('alert')).toHaveProperty('textContent',expect.stringContaining('lacks native household evidence'));
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
});

it('distinguishes the required baseline from an infeasible no-trade diagnostic',async()=>{
  const baseline=structuredClone(result);
  baseline.recommendation.selected_candidate.id='baseline';
  baseline.search.proposals.candidates[0].id='baseline';
  baseline.recommendation.feasibility={hold:{feasible:false,bond_shortfall_usd:78000,bonds_usd:448000,cash_usd:78000,allocation:{US:6000000,Bonds:448000}},baseline:{bonds_usd:526000,allocation:{US:6000000,Bonds:526000}}};
  baseline.recommendation.mandate.bond_floor_usd=526000;
  baseline.comparisons.plan_vs_baseline.candidate_b='baseline';
  baseline.comparisons.plan_vs_baseline.decision.reason='structural_equality';
  Object.assign(baseline.comparisons.plan_vs_baseline.decision.goals[0],{delta:0,ci95:0,unchanged_on_sample:true,structurally_unchanged:true});
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>baseline})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('heading',{name:'Required rebalance only',hidden:true})).toBeTruthy();
  expect(screen.getByRole('region',{name:'IBKR allocation before and after trades'})).toBeTruthy();
  expect(screen.queryByText(/Bond shortfall:/)).toBeNull();
  expect(document.querySelector('.trade-reason').open).toBe(false);
});

it('uses validated native resource selection even when old goal bands tie',async()=>{
  const promoted=structuredClone(result);
  promoted.search.selection_eligible=true;
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>promoted})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('heading',{name:'Household benefit supported',hidden:true})).toBeTruthy();
});
it('rejects old authority even if goal evidence is present',async()=>{
  const stale=structuredClone(result);stale.recommendation.authority='merrillfront-trade-recommend-v2';
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>stale})));
  render(<TradeRecommendation/>);
  expect(await screen.findByRole('alert')).toBeTruthy();
  expect(screen.queryByRole('link',{name:'Download review + lots'})).toBeNull();
});
