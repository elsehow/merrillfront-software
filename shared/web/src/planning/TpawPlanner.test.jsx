// @vitest-environment jsdom
import {afterEach,expect,it,vi} from 'vitest';
import {cleanup,fireEvent,render,screen,waitFor} from '@testing-library/react';
import TpawPlanner from './TpawPlanner.jsx';
import {nativeReceipt} from './nativeCheckFixture.js';

const reply=data=>Promise.resolve({ok:true,json:async()=>data});
const chainA=[{life:'work2027rentkids3',until_year:2027,held_stock:.91}];
const chainB=[...chainA,{life:'work2027rentkids3',until_year:2028,held_stock:.7}];
const paths=['work2027rentkids3','work2047rentkids2'];
const props={life:paths[0],chain:chainA,contextId:'context',recommendationId:'basket',count:2};
const region=()=>screen.queryByRole('region',{name:`Native Check: ${paths[0]}`});
function receipt(call,overrides={}) {
  return {...nativeReceipt(call.selected),context_id:call.context_id,chain:call.chain,
    recommendation_id:call.recommendation_id,...overrides};
}
function stubFetch(calls) {
  vi.stubGlobal('fetch',vi.fn((url,options)=>{
    if(url.endsWith('/preview'))return new Promise(resolve=>calls.push({...JSON.parse(options.body),resolve}));
    if(url.endsWith('/spending'))return reply({categories:[{name:'Food',ttm_usd:12000}],manual:[],notes:[],window_start:'2026-01-01',window_end:'2026-08-31',cad_usd:.75});
    if(url.endsWith('/mapping'))return reply({Food:'essential'});
    return reply({ladder:[]});
  }));
}
afterEach(()=>{cleanup();vi.unstubAllGlobals();});

it('asks for the published basket and exact selected schedule, without another allocation chooser',async()=>{
  const calls=[];stubFetch(calls);render(<TpawPlanner {...props}/>);
  await waitFor(()=>expect(calls).toHaveLength(1));
  expect(calls[0]).toMatchObject({selected:[paths[0]],chain:chainA,context_id:'context',recommendation_id:'basket'});
  expect(screen.queryByRole('combobox',{name:'Path shown'})).toBeNull();
  calls[0].resolve(await reply(receipt(calls[0])));
  await waitFor(()=>expect(region()).toBeTruthy());
  expect(screen.queryByText(/0.5% annual portfolio drag/)).toBeNull();
});

it('hides a previous result immediately and ignores late replies from another schedule',async()=>{
  const calls=[];stubFetch(calls);const view=render(<TpawPlanner {...props}/>);
  await waitFor(()=>expect(calls).toHaveLength(1));
  view.rerender(<TpawPlanner {...props} chain={chainB}/>);
  await waitFor(()=>expect(calls).toHaveLength(2));
  calls[1].resolve(await reply(receipt(calls[1])));
  await waitFor(()=>expect(region()).toBeTruthy());
  calls[0].resolve(await reply(receipt(calls[0],{lives:[{id:paths[0],title:'Stale result'}]})));
  await waitFor(()=>expect(screen.queryByRole('region',{name:'Native Check: Stale result'})).toBeNull());
  view.rerender(<TpawPlanner {...props} life={paths[1]} chain={chainB} count={1}/>);
  expect(region()).toBeNull();
  await waitFor(()=>expect(calls).toHaveLength(3));
  expect(calls[2].selected).toEqual([paths[1]]);
});

it('requires a publication and selected life before requesting a calculation',async()=>{
  const calls=[];stubFetch(calls);const view=render(<TpawPlanner {...props} recommendationId={undefined}/>);
  expect(screen.getByText('Recommendation pending')).toBeTruthy();
  await waitFor(()=>expect(fetch.mock.calls.some(([u])=>u.endsWith('/spending'))).toBe(true));
  expect(calls).toEqual([]);
  view.rerender(<TpawPlanner {...props} life={undefined} chain={null} count={0}/>);
  expect(screen.getByText('No paths are selected. Select at least one in Plan.')).toBeTruthy();
  expect(calls).toEqual([]);
});

it('invalidates Check when the published basket changes at the same allocation',async()=>{
  const calls=[];stubFetch(calls);const view=render(<TpawPlanner {...props}/>);
  await waitFor(()=>expect(calls).toHaveLength(1));
  calls[0].resolve(await reply(receipt(calls[0])));
  await waitFor(()=>expect(region()).toBeTruthy());
  view.rerender(<TpawPlanner {...props} recommendationId="next-basket"/>);
  expect(region()).toBeNull();
  await waitFor(()=>expect(calls).toHaveLength(2));
  expect(calls[1].recommendation_id).toBe('next-basket');
  calls[1].resolve(await reply(receipt(calls[0])));
  await waitFor(()=>expect(screen.getByRole('alert').textContent).toContain('does not match'));
  expect(region()).toBeNull();
});

it('reuses in-flight and completed native and spending results across tab remounts',async()=>{
  const calls=[];stubFetch(calls);const cache={previews:new Map(),spending:new Map()};
  let view=render(<TpawPlanner {...props} cache={cache}/>);
  await waitFor(()=>expect(calls).toHaveLength(1));view.unmount();
  view=render(<TpawPlanner {...props} cache={cache}/>);
  calls[0].resolve(await reply(receipt(calls[0])));
  await waitFor(()=>expect(region()).toBeTruthy());view.unmount();
  view=render(<TpawPlanner {...props} chain={[...chainA]} cache={cache}/>);
  expect(region()).toBeTruthy();expect(calls).toHaveLength(1);
  expect(fetch.mock.calls.filter(([u])=>u.endsWith('/spending'))).toHaveLength(1);
  view.rerender(<TpawPlanner {...props} contextId="changed-household" cache={cache}/>);
  expect(region()).toBeNull();
  await waitFor(()=>expect(calls).toHaveLength(2));
});

it('matches native schedules by values regardless of JSON property order',async()=>{
  const calls=[];stubFetch(calls);render(<TpawPlanner {...props}/>);
  await waitFor(()=>expect(calls).toHaveLength(1));
  calls[0].resolve(await reply(receipt(calls[0],{chain:[{held_stock:.91,life:'work2027rentkids3',until_year:2027}]})));
  await waitFor(()=>expect(region()).toBeTruthy());
});

it('refuses legacy preview results even with the current context and basket identity',async()=>{
  const calls=[];stubFetch(calls);render(<TpawPlanner {...props}/>);
  await waitFor(()=>expect(calls).toHaveLength(1));
  calls[0].resolve(await reply(receipt(calls[0],{kind:'tpaw_plan_comparison'})));
  await waitFor(()=>expect(screen.getByRole('alert').textContent).toContain('does not match'));
  expect(region()).toBeNull();
});


it('only an explicit calculation click fills a missing native cache, and that intent stays with its request',async()=>{
  const calls=[];stubFetch(calls);const view=render(<TpawPlanner {...props}/>);
  await waitFor(()=>expect(calls).toHaveLength(1));
  expect(calls[0].compute).toBeUndefined();
  calls[0].resolve({ok:false,json:async()=>({error:'The native Check trajectories require an explicit calculation'})});
  fireEvent.click(await screen.findByRole('button',{name:'Calculate Check'}));
  await waitFor(()=>expect(calls).toHaveLength(2));
  expect(calls[1]).toMatchObject({compute:true,recommendation_id:'basket',context_id:'context',chain:chainA});
  view.rerender(<TpawPlanner {...props} recommendationId="new-basket"/>);
  await waitFor(()=>expect(calls).toHaveLength(3));
  expect(calls[2].compute).toBeUndefined();
});
