// @vitest-environment jsdom
import {afterEach, expect, it, vi} from 'vitest';
import {cleanup, fireEvent, render, screen, waitFor} from '@testing-library/react';
import PlanningApp from './PlanningApp.jsx';
import {fakePlan,fakePublication} from './forkFixture.js';
import {selectedLives} from './fork-model.js';

const stressed = 'study';
const plan = () => fakePlan();
const reply = data => Promise.resolve({ok:true,json:async () => data});
function stubFetch(previews, forks = plan(), target = null) {
  vi.stubGlobal('fetch',vi.fn((url,options) => {
    if (url.endsWith('/forks')) return reply(forks);
    if (url.endsWith('/allocation-target')) return reply(target || {kind:'native_recommendation_pending',reason:'Recommendation pending'});
    if (url.endsWith('/context')) return reply({context_id:forks.context_id});
    if (url.endsWith('/preview')) { previews.push(JSON.parse(options.body)); return new Promise(() => {}); }
    if (url.endsWith('/spending')) return reply({categories:[],manual:[],notes:[],window_start:'2026-01-01',window_end:'2026-08-31',cad_usd:.75});
    if (url.endsWith('/mapping')) return reply({});
    return reply({ladder:[]});
  }));
}

const nativePlan=plan;
afterEach(() => {cleanup(); localStorage.clear(); vi.unstubAllGlobals(); window.history.replaceState(null,'','/');});

it('native inputs keep life selection available without inventing a recommendation or running Check',async()=>{
  const forks=nativePlan(),previews=[];
  stubFetch(previews,forks,{context_id:forks.context_id,selection_id:'selected',selected:selectedLives(forks),
    reason:'Recommendation pending',kind:'native_recommendation_pending'});
  render(<PlanningApp/>);
  const pending=await screen.findByRole('region',{name:'Allocation recommendation pending'});
  expect(pending.textContent).toContain('3 of 3 paths selected');
  expect(pending.textContent).not.toContain('91%');
  expect(screen.queryByText('Keep what you hold.')).toBeNull();
  expect(screen.getAllByRole('button',{pressed:true})).toHaveLength(3);
  fireEvent.click(screen.getByRole('button',{name:/^Study/}));
  expect(pending.textContent).toContain('2 of 3 paths selected');
  fireEvent.click(screen.getByRole('link',{name:'Check'}));
  await screen.findByText(/Recommendation pending/);
  expect(previews).toEqual([]);
});

it('native Optimize starts only the background joint search and adopts its published target',async()=>{
  const forks=nativePlan(),selected=selectedLives(forks).sort(),previews=[],posts=[];
  const {policy_projection:projection,conditional_policy:policy}=fakePublication(forks);
  let published=false;
  const pending={kind:'native_recommendation_pending',context_id:forks.context_id,selection_id:'selection',selected,reason:'Recommendation pending'};
  const target={context_id:forks.context_id,selection_id:'selection',selected,recommendation_id:'publication',
    household_stock_percent:80,conditional_policy:policy,policy_projection:projection,
    // This fixture exercises publication switching, not broker display arithmetic.
    reason:'Published fixture'};
  const job={kind:'native_recommendation_job_status',schema_version:1,job_id:'job',context_id:forks.context_id,
    selection_id:'selection',recommendation_eligible:false,execution_authority:false};
  vi.stubGlobal('fetch',vi.fn((url,options)=>{
    if(url.endsWith('/forks'))return reply(forks);
    if(url.endsWith('/allocation-target'))return reply(published?target:pending);
    if(url.endsWith('/context'))return reply({context_id:forks.context_id});
    if(url.endsWith('/native-search')){
      if(options?.method==='POST'){posts.push(JSON.parse(options.body));return reply({...job,phase:'running',active:true});}
      return reply(published?{...job,phase:'published',active:false,publication_id:'publication'}:
        {kind:job.kind,schema_version:1,phase:'idle',active:false,recommendation_eligible:false,execution_authority:false});
    }
    if(url.endsWith('/preview')){previews.push(JSON.parse(options.body));return new Promise(()=>{});}
    if(url.endsWith('/spending'))return reply({categories:[],manual:[],notes:[],window_start:'2026-01-01',window_end:'2026-08-31',cad_usd:.75});
    if(url.endsWith('/mapping'))return reply({});
    if(url.endsWith('/household-search') || url.endsWith('/trades/recommend'))throw new Error('Legacy search invoked');
    return reply({ladder:[]});
  }));
  window.history.replaceState(null,'','/optimize');render(<PlanningApp/>);
  await screen.findByRole('button',{name:'Find household recommendation'});
  await waitFor(()=>expect(screen.getByRole('button',{name:'Find household recommendation'}).disabled).toBe(false));
  expect(posts).toEqual([]);
  fireEvent.click(screen.getByRole('button',{name:'Find household recommendation'}));
  await screen.findByText('Evaluating household plans');
  expect(posts).toEqual([{context_id:forks.context_id,selection_id:'selection'}]);
  published=true;window.dispatchEvent(new Event('focus'));
  await screen.findByText('Recommendation ready');
  fireEvent.click(screen.getByRole('link',{name:'Plan'}));
  await waitFor(()=>expect(screen.getByRole('region',{name:'Recommended allocation to stocks'}).textContent).toContain('80%stocks'));
  fireEvent.click(screen.getByRole('link',{name:'Check'}));
  await waitFor(()=>expect(previews).toHaveLength(1));
  expect(previews[0].recommendation_id).toBe('publication');
  expect(previews[0].chain).toEqual(policy.chains[previews[0].selected[0]]);
  // Revocation is shared even when household context and life choices have
  // not changed (for example, an independently bound model file changed).
  published=false;fireEvent.focus(window);
  await screen.findByText(/Recommendation pending/);
  fireEvent.click(screen.getByRole('link',{name:'Plan'}));
  await screen.findByRole('region',{name:'Allocation recommendation pending'});
  expect(screen.queryByRole('region',{name:'Recommended allocation to stocks'})).toBeNull();
  fireEvent.click(screen.getByRole('link',{name:'Optimize'}));
  await screen.findByRole('button',{name:'Find household recommendation'});
  expect(screen.queryByText('Recommendation ready')).toBeNull();
  expect(previews).toHaveLength(1);
  expect(posts).toHaveLength(1);
});


it('Plan and Check use the published continuation instead of selecting the incumbent again',async()=>{
  const forks={...fakePlan(),context_id:'current'}, target=fakePublication(forks);
  const policy=target.conditional_policy;
  const previews=[];stubFetch(previews,forks,target);
  render(<PlanningApp/>);
  await waitFor(()=>expect(screen.getByRole('region',{name:'Recommended allocation to stocks'}).textContent).toContain('80%stocks'));
  expect(screen.getByText('Shared with Optimize and Check.')).toBeTruthy();
  fireEvent.click(screen.getByRole('link',{name:'Check'}));
  await waitFor(()=>expect(previews).toHaveLength(1));
  expect(previews[0].chain).toEqual(policy.chains[previews[0].selected[0]]);
  expect(previews[0].chain.every(s=>s.held_stock===.8)).toBe(true);
});




it('refuses a plan for another tree and offers a retry', async () => {
  stubFetch([], {...plan(), kind:'tpaw_plan_comparison'});
  render(<PlanningApp/>);
  expect((await screen.findByRole('alert')).textContent).toContain('The plan does not match this view.');
  expect(screen.getByRole('button',{name:'Retry'})).toBeTruthy();
});

it('sends the atomic recommendation identity with Check’s published continuation',async()=>{
  const forks={...plan(),context_id:'snapshot'};
  const selected=selectedLives(forks,new Set());
  const target=fakePublication(forks,{selected});
  const policy=target.conditional_policy;
  const previews=[];stubFetch(previews,forks,target);
  window.history.replaceState(null,'','/check');
  render(<PlanningApp/>);
  await waitFor(()=>expect(previews).toHaveLength(1));
  expect(previews[0].recommendation_id).toBe(target.recommendation_id);
  expect(previews[0].chain).toEqual(policy.chains[previews[0].selected[0]]);
  fireEvent.click(screen.getByRole('link',{name:'Plan'}));
  expect(screen.getByText('CASH GOALS FUNDED')).toBeTruthy();
  const path=screen.getByRole('button',{name:'Study: essentials at risk —, cash goals funded —'});
  fireEvent.mouseEnter(path);
  expect(screen.getByRole('tooltip').textContent).not.toContain('most likely choice');
  expect(screen.getByRole('tooltip').textContent).not.toContain('Gift per child');
});

it('restores Optimize as a direct route and preserves Plan selections across tabs',async()=>{
  stubFetch([]);
  localStorage.setItem('merrillfront:plan-paths:v1',JSON.stringify([stressed]));
  window.history.replaceState(null,'','/optimize');
  render(<PlanningApp/>);
  expect(screen.getByRole('link',{name:'Optimize'}).getAttribute('aria-current')).toBe('page');
  fireEvent.click(screen.getByRole('link',{name:'Plan'}));
  expect(await screen.findByRole('button',{name:'Study: not selected'})).toBeTruthy();
  fireEvent.click(screen.getByRole('link',{name:'Optimize'}));
  expect(window.location.pathname).toBe('/optimize');
  expect(JSON.parse(localStorage.getItem('merrillfront:plan-paths:v1'))).toEqual([stressed]);
});


it('changing selection revokes the visible recommendation until a new shared result arrives',async()=>{
  const forks=fakePlan(),published=fakePublication(forks),previews=[];
  vi.stubGlobal('fetch',vi.fn((url,options)=>{
    if(url.endsWith('/forks'))return reply(forks);
    if(url.endsWith('/context'))return reply({context_id:forks.context_id});
    if(url.endsWith('/allocation-target')){
      const {selected}=JSON.parse(options.body);
      return reply(selected.length===3 ? published : {kind:'native_recommendation_pending',
        context_id:forks.context_id,selection_id:'changed',selected,reason:'Recommendation pending'});
    }
    if(url.endsWith('/preview')){previews.push(JSON.parse(options.body));return new Promise(()=>{});}
    return reply({});
  }));
  render(<PlanningApp/>);
  await screen.findByText('Shared with Optimize and Check.');
  fireEvent.click(screen.getByRole('button',{name:/^Study/}));
  const pending=await screen.findByRole('region',{name:'Allocation recommendation pending'});
  expect(pending.textContent).toContain('2 of 3 paths selected');
  expect(screen.queryByText('Shared with Optimize and Check.')).toBeNull();
  expect(JSON.parse(localStorage.getItem('merrillfront:plan-paths:v1'))).toEqual([stressed]);
  fireEvent.click(screen.getByRole('checkbox',{name:'root, then Keep working: 2 of 2 paths selected'}));
  expect(pending.textContent).toContain('0 of 3 paths selected');
  fireEvent.click(screen.getByRole('link',{name:'Check'}));
  await screen.findByText(/Recommendation pending/);
  expect(previews).toEqual([]);
});

it('rejects a retained preview plan instead of running a browser optimizer',async()=>{
  stubFetch([],{...fakePlan(),kind:'tpaw_fork_plan',paths_per_case:1000});
  render(<PlanningApp/>);
  await screen.findByRole('alert');
  expect(screen.queryByRole('region',{name:'Recommended allocation to stocks'})).toBeNull();
});

it.each([{selected:['study']},{selected:[]}])('hydrates saved server selection $selected without writing on load or focus',async ({selected})=>{
  const forks={...fakePlan(),saved_selection:{context_id:fakePlan().context_id,selected}};
  // A stale browser preference must not overwrite the shared household choice.
  localStorage.setItem('merrillfront:plan-paths:v1',JSON.stringify(['study']));
  stubFetch([],forks,{kind:'native_recommendation_pending',selected,reason:'Recommendation pending'});
  render(<PlanningApp/>);
  const pending=await screen.findByRole('region',{name:'Allocation recommendation pending'});
  expect(pending.textContent).toContain(`${selected.length} of 3 paths selected`);
  await waitFor(()=>expect(fetch.mock.calls.some(([url])=>url.endsWith('/allocation-target'))).toBe(true));
  fireEvent.focus(window);
  window.dispatchEvent(new Event('merrillfront:recommendation'));
  await waitFor(()=>expect(fetch.mock.calls.filter(([url])=>url.endsWith('/allocation-target')).length).toBeGreaterThanOrEqual(3));
  expect(fetch.mock.calls.filter(([url])=>url.endsWith('/allocation-target')).every(([,options])=>options.method==='GET')).toBe(true);
  fireEvent.click(screen.getByRole('button',{name:/^Study/}));
  await waitFor(()=>expect(fetch.mock.calls.some(([url,options])=>url.endsWith('/allocation-target') && options.method==='POST')).toBe(true));
  const writes=fetch.mock.calls.filter(([url,options])=>url.endsWith('/allocation-target') && options.method==='POST');
  expect(writes).toHaveLength(1);
  expect(JSON.parse(writes[0][1].body).selected).toEqual(selected.length ? [] : ['study']);
});
