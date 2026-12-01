// @vitest-environment jsdom
import {afterEach,expect,it,vi} from 'vitest';
import {cleanup,render,screen,waitFor} from '@testing-library/react';
import AllocationTab from './AllocationTab.jsx';
import {useLiveAllocation} from './useLiveAllocation.js';
function Connected({plan,selected}){const target=useLiveAllocation(plan,selected);return <AllocationTab plan={plan} target={target}/>;}
vi.mock('./NativeSearch.jsx',()=>({default:({allocationId})=>allocationId?<span>Trades for {allocationId}</span>:null}));
const accounts=[{name:'IBKR Taxable',owner:'member_a',account_type:'Taxable',balance_usd:1000,equity_usd:600,bond_usd:300,cash_usd:100},
  {name:'Other taxable',owner:'member_b',account_type:'Taxable',balance_usd:200,equity_usd:100,bond_usd:0,cash_usd:100}];
const plan={context_id:'snapshot-a',accounts};
const target={stock:560,bond:340,cash:100,total:1000,stockPercent:62.2,bondPercent:37.8,delta:-40,cashToDeploy:0,household_stock_percent:60,allocation_id:'a'};
afterEach(()=>{cleanup();vi.unstubAllGlobals();});
it('uses the shared target and immediately hides old trades when the selected paths change',async()=>{
  let complete;
  const fetcher=vi.fn().mockResolvedValueOnce({ok:true,json:async()=>target}).mockImplementation(()=>new Promise(r=>{complete=r;}));
  vi.stubGlobal('fetch',fetcher);
  const view=render(<Connected plan={plan} selected={['a']}/>);
  expect(await screen.findByText('Trades for a')).toBeTruthy();
  expect(screen.getByRole('heading',{name:/62.2% stocks/})).toBeTruthy();
  expect(screen.getByRole('rowheader',{name:/Other taxable/})).toBeTruthy();
  view.rerender(<Connected plan={plan} selected={['b']}/>);
  expect(screen.queryByText('Trades for a')).toBeNull();
  await waitFor(()=>expect(fetcher).toHaveBeenCalledTimes(2));
  expect(JSON.parse(fetcher.mock.calls[1][1].body)).toMatchObject({context_id:'snapshot-a',selected:['b']});
  complete({ok:true,json:async()=>({...target,allocation_id:'b'})});
  expect(await screen.findByText('Trades for b')).toBeTruthy();
});
it('withholds trades when the server rejects a stale planning context',async()=>{
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:false,json:async()=>({error:'These balances differ. Refresh Plan.'})})));
  render(<Connected plan={plan} selected={['a']}/>);
  expect(await screen.findByText(/These balances differ/)).toBeTruthy();
  expect(screen.queryByText(/Trades for/)).toBeNull();
});
