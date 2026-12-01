import {render,screen,cleanup,fireEvent} from '@testing-library/preact';
import {afterEach,expect,test,vi} from 'vitest';
const state=vi.hoisted(()=>({response:{},options:null}));
vi.mock('@tanstack/react-query',()=>({useQueryClient:()=>({invalidateQueries:vi.fn()}),useQuery:options=>{state.options=options;return state.response;}}));
vi.mock('../../src/components/shared/PlotlyChart.jsx',()=>({PlotlyChart:()=> <div data-testid="plot"/>}));
import {HouseholdComparison} from '../../src/components/HouseholdComparison.jsx';
afterEach(cleanup);
const comparison=()=>({provenance:{status:'verified'},n_common_seeds:64,verdict:{kind:'wash'},decision:{framework:'household-improvement-first-v1',direction:0,reason:'unresolved'},goals:[{id:'travel',delta:0,ci95:0,consequence:'0'}]});
function result(){return {engine:'merrillfront-household-score-v1',paths:64,as_of:'2026-10-05',policy:'tpawg-with-housing',
  recommendation:{authority:'merrillfront-trade-recommend-v3'},
  comparisons:{plan_vs_baseline:comparison()},
  security_risk:{measured_direct_fraction:.98,prior_symbols:['NEW'],calibrated_on:'2026-10-05'},
  exposures:{warnings:['VT holdings need refreshing'],candidates:{plan:{positions_before:10,positions_after:8,fees_usd:4,unresolved_before_usd:5,unresolved_after_usd:4,
    changes:[{name:'Example',before_usd:100,after_usd:50}]}}},
  limitations:['Native tax estimates remain provisional.'],receipt:{}};}
test('runs on request and presents native lifetime goals with sampling uncertainty',()=>{
  state.response={data:result()};
  render(<HouseholdComparison activeTarget="target"/>);
  expect(state.options.enabled).toBe(false);
  expect(screen.queryByTestId('plot')).toBeNull();
  fireEvent.click(screen.getByText('Find household recommendation'));
  expect(state.options.enabled).toBe(true);
  expect(state.options.staleTime).toBe(0);
  expect(state.options.refetchOnWindowFocus).toBe(false);
  expect(screen.getAllByTestId('plot')).toHaveLength(2);
  expect(screen.getByRole('alert').textContent).toContain('VT holdings need refreshing');
  expect(state.options.queryKey).toContain('household-search-v6');
  expect(screen.getByText(/Goal diagnostics do not select/)).toBeTruthy();
  expect(screen.getByText(/Bars show simulation sampling uncertainty/)).toBeTruthy();
});
test('withholds old results while fetching and rejects unverified worlds',()=>{
  state.response={data:result(),isFetching:true};
  const view=render(<HouseholdComparison activeTarget="target"/>);
  fireEvent.click(screen.getByText('Find household recommendation'));
  expect(screen.getByRole('status')).toBeTruthy();
  expect(screen.queryByTestId('plot')).toBeNull();
  state.response={data:result()};
  state.response.data.comparisons.plan_vs_baseline.provenance.status='unverified';
  view.rerender(<HouseholdComparison activeTarget="target"/>);
  expect(screen.getByRole('alert')).toBeTruthy();
  expect(screen.queryByTestId('plot')).toBeNull();
});

test('does not label a cached broad-sleeve result as company-risk evaluation',()=>{
  const data=result();delete data.security_risk;
  state.response={data};
  render(<HouseholdComparison activeTarget="target"/>);
  fireEvent.click(screen.getByText('Find household recommendation'));
  expect(screen.getByRole('alert').textContent).toContain('lacks a verified company-risk model');
  expect(screen.queryByTestId('plot')).toBeNull();
});

test('shows one recommendation and unresolved value instead of a fabricated zero',()=>{
  const data=result();
  data.search={status:'no_supported_advantage',explanation:'No eligible improvement confirmed',blockers:['Calibration incomplete'],
    proposals:{candidates:[{id:'reference',fees_usd:4,losses_harvested_usd:50},{id:'largest_three',fees_usd:10,losses_harvested_usd:80}],excluded:[],configured_cash_minimum_usd:2000,reference_kind:"tax_aware"},
    cash_values:{largest_three:{status:'unresolved',value_usd:null}},search_scope:'Finite search'};
  state.response={data};
  render(<HouseholdComparison activeTarget="target"/>);
  fireEvent.click(screen.getByText('Find household recommendation'));
  expect(screen.getByText('Use the feasible rebalance')).toBeTruthy();
  expect(screen.getByText('No eligible improvement confirmed')).toBeTruthy();
  expect(screen.getAllByText('Unresolved')).toHaveLength(2);
  expect(screen.queryByRole('radio')).toBeNull();
});

test('rejects results from the old household comparator',()=>{
  const data=result();delete data.comparisons.plan_vs_baseline.decision;
  state.response={data};
  render(<HouseholdComparison activeTarget="target"/>);
  fireEvent.click(screen.getByText('Find household recommendation'));
  expect(screen.getByRole('alert')).toBeTruthy();
  expect(screen.queryByTestId('plot')).toBeNull();
});
