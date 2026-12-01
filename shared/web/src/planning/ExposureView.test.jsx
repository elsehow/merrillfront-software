// @vitest-environment jsdom
import {afterEach,expect,it,vi} from 'vitest';
import {cleanup,fireEvent,render,screen,waitFor} from '@testing-library/react';
import ExposureView from './ExposureView.jsx';
const data={schema_version:1,companies:[{id:'company',name:'Example company',direct_usd:100,funds_usd:50,assumed_vt_usd:25,total_usd:175,contributions:[{account:'Roth',symbol:'VT',value_usd:25,identity:'identifier'}]}],equity_usd:200,mapped_usd:175,unresolved_usd:25,assumed_equity_usd:50,inferred_identity_usd:0,warnings:[],reports:[{account:'Broker',as_of:'2026-10-02'}],plan_date:'2026-09-04',as_of:'2026-10-05',policy:{assumed_on:'2026-10-05',max_checked_age_days:7,max_holdings_age_days:{ishares:7,vanguard:60}},sources:[{symbol:'VT',page:'https://example.com',as_of:'2026-08-31',checked_on:'2026-10-05',warnings:[]}],gaps:[],account_sources:[]};
afterEach(()=>{cleanup();vi.unstubAllGlobals();});
function setup(d=data){vi.stubGlobal('fetch',vi.fn(async()=>({ok:true,json:async()=>d})));render(<ExposureView/>);}
it('adds reported and assumed exposure without shrinking the denominator',async()=>{
  setup();const row=await screen.findByRole('button',{name:/Example company/});
  expect(row.textContent).toContain('87.50%');
  fireEvent.click(row);expect(screen.getByText('Roth · VT: $25')).toBeTruthy();
  expect(screen.getByText(/These are exposures, not a diversification benefit/)).toBeTruthy();
});
it('puts stale-source warnings above the chart, not only in details',async()=>{
  setup({...data,warnings:['VT: Holdings are 70 days old (limit 60)']});
  const warning=await screen.findByRole('alert');expect(warning.textContent).toContain('70 days old');
  expect(warning.closest('details')).toBeNull();
});
it('reports an unavailable projection without inventing zero holdings',async()=>{
  vi.stubGlobal('fetch',vi.fn(async()=>({ok:false})));render(<ExposureView/>);
  expect(await screen.findByRole('alert')).toBeTruthy();expect(screen.queryByText('0.00%')).toBeNull();
});

it('automatically checks an overdue source once and then reloads the dated projection',async()=>{
  let reads=0;
  const fetcher=vi.fn(async(url)=>({ok:true,json:async()=>url.endsWith('/refresh')?{success:true}:{...data,refresh_due:reads++===0}}));
  vi.stubGlobal('fetch',fetcher);render(<ExposureView/>);
  await waitFor(()=>expect(fetcher).toHaveBeenCalledTimes(3));
  expect(fetcher).toHaveBeenNthCalledWith(2,'/api/planning/exposures/refresh',{method:'POST'});
  expect(await screen.findByRole('button',{name:'Refresh fund holdings'})).toBeTruthy();
});
