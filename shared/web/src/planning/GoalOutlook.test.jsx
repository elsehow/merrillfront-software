// @vitest-environment jsdom
import {afterEach, expect, it} from 'vitest';
import {cleanup, fireEvent, render, screen} from '@testing-library/react';
import GoalOutlook, {goalColor, goalOutlook, costText} from './GoalOutlook.jsx';
afterEach(cleanup);
const histogram = (expected,max=1) => ({min:0,max,samples:1000,bins:[{low:expected,high:expected,count:1000}]});
const q = (a,b=a,c=b) => ({p10:a,p50:b,p90:c});
const comparison=(classification='equivalent',extra={})=>({classification,critical:false,mean_interval_95:[0,0],mean_tolerance:.1,path_tolerance:.2,worse_probability:0,worse_probability_interval_95:[0,.004],probability_limit:.05,samples:1000,...extra});
const goal = (expected,cost,extra={}) => ({id:'travel_international',label:'International family trips',priority:1,status:'scored',probability_complete:.4,start_year:2026,end_year:2050,
  useful:{comparison:comparison(cost>0 ? 'tradeoff' : 'equivalent',{mean_interval_95:cost>0 ? [.1,.2] : [0,0]}),histogram:histogram(expected),kind:'trips_per_year',expected,target:1,range:q(.5,.9,1),acceptable_probability:.95,definition:'Whole family, draft minimum',below_minimum_years:q(0,0,2),longest_below_minimum:q(0,0,1),cost_vs_planned:cost == null ? null : {expected:cost,range:q(cost)}},...extra});
const gift = (child,expected,extra={}) => ({histogram:histogram(expected,5e6),child,year:2058,expected_usd:expected,amount_usd:q(1e6,expected,5e6),total_target_usd:5e6,...extra});
const oneCase = (goals,gifts=[]) => ({life_id:'a',goals,gifts,essential_comparison:comparison(),essential_shortfall_probability:0,essential_years:78,expected_essential_years_funded:78,essential_years_histogram:histogram(78,78),essential_years_cost_vs_planned:{expected:0,range:q(0)}});
const receipt = (planned,full) => ({goal_reporting_version:7,paths_per_case:1000,cad_usd:.73,lives:[{id:'a'}],alternatives:[{id:'tpaw',cases:full},{id:'planned_spending',cases:planned}]});

it('uses paired per-plan differences instead of subtracting unrelated range endpoints', () => {
  const out = goalOutlook([oneCase([goal(.9,.1)]),oneCase([goal(.2,.05)])])[0];
  expect(out.expected).toEqual([.2,.9]);
  expect(out.cost).toEqual([.05,.1]);
  expect(out.probability).toBe(.95);
  expect(goalColor(out.probability)).toBe('green');
});
it('keeps meaningful minima separate from the full wish-list target', () => {
  const view=render(<GoalOutlook result={receipt([oneCase([goal(1,null)])],[oneCase([goal(.9,.1)])])}/>);
  expect(screen.getByRole('columnheader',{name:/Current trajectory/})).toBeTruthy();
  expect(screen.getByRole('columnheader',{name:/If we spend the allowance/})).toBeTruthy();
  expect(screen.getByText('0.1 fewer trip equivalents/yr')).toBeTruthy();
  expect(screen.queryByText(/expected funding/)).toBeNull();
  expect(screen.getAllByRole('img',{name:'Green'})).toHaveLength(2);
  view.rerender(<GoalOutlook result={{...receipt([],[]),goal_reporting_version:3}}/>);
  expect(screen.queryByText('Your goals, in useful units')).toBeNull();
});
it('does not conceal small sacrifices or negative costs', () => {
  expect(costText([.002,.005],'trips_per_year',.73)).toBe('<0.01 fewer trip equivalents/yr');
  expect(costText([0,0],'years',.73)).toBe('No expected reduction');
  expect(costText([-1,-.5],'trips_per_year',.73)).toBe('0.5–1 more trip equivalents/yr');
  expect(costText([73,146],'monthly_usd',.73)).toBe('$100–$200 less /mo');
});
it('never greenlights missing or unsupported goals', () => {
  expect(goalOutlook([oneCase([goal(1,null)]),oneCase([])])[0].probability).toBeNull();
  expect(goalColor(null)).toBe('unknown');
  render(<GoalOutlook result={receipt([oneCase([goal(0,null,{status:'not_scored',reason:'Needs ownership state'})])],[oneCase([goal(0,null,{status:'not_scored'})])])}/>);
  expect(screen.getAllByText('Not scored')).toHaveLength(2);
});
it('leaves gifts to the Plan tab: no gift panel and neither gift goal tier', () => {
  const goals=[goal(1,null,{id:'child_gift_base',label:'Base gift'}),goal(1,null,{id:'child_gift_stretch',label:'Stretch gift'}),goal(1,null)];
  render(<GoalOutlook result={receipt([oneCase(goals,[gift(1,4e6)])],[oneCase(goals,[gift(1,3e6,{cost_vs_planned:{expected:1e6,range:q(1e6)}})])])}/>);
  expect(document.querySelector('.gift-outlook')).toBeNull();
  expect(screen.queryByText(/Estimated gifts/)).toBeNull();
  expect(screen.queryByText('Base gift')).toBeNull(); expect(screen.queryByText('Stretch gift')).toBeNull();
  expect(screen.getByRole('rowheader',{name:/International family trips/})).toBeTruthy();
});

it('opens both native-unit likelihood bars across the full row from either column without explanatory paragraphs', () => {
  render(<GoalOutlook result={receipt([oneCase([goal(1,null)])],[oneCase([goal(.9,.1)])])}/>);
  const row=screen.getByRole('rowheader',{name:/International family trips/}).closest('tr');
  fireEvent.click(row.querySelectorAll('button')[1]);
  expect([...row.querySelectorAll('button')].every(b => b.getAttribute('aria-expanded')==='true')).toBe(true);
  const expanded=row.nextElementSibling;
  expect(expanded.querySelector('td').colSpan).toBe(3);
  expect(expanded.querySelectorAll('.distribution-bars')).toHaveLength(1);
  expect(expanded.querySelectorAll('.distribution-track')).toHaveLength(2);
  expect(expanded.querySelectorAll('.distribution-expected')).toHaveLength(2);
  expect(expanded.querySelector('p')).toBeNull();
  expect(expanded.textContent).not.toContain('minimum');
  expect(expanded.querySelector('.distribution-track').getAttribute('aria-label')).toContain('trip equivalents/yr');
  fireEvent.click(row.querySelector('button'));
  expect(document.querySelector('.goal-distribution-row')).toBeNull();
});
it('leaves homes to the Plan tab: no housing section and no home aspiration rows', () => {
  const r=receipt([oneCase([goal(0,null,{id:'empty_nest_grade_r1',status:'not_scored',label:'Confusing home row'})])],[oneCase([])]);
  r.lives[0].housing_schedule=[{phase:'current',start_year:2026,end_year:2028,tenure:'rent',home:{beds:2,neighbourhood:'mount_pleasant',property_type:'condo',price_percentile:80},monthly_rent_cad:3695,optional_upgrades:[]},{phase:'empty_nest',start_year:2051,end_year:2103,tenure:'rent',home:{beds:2,neighbourhood:'mount_pleasant',property_type:'condo',price_percentile:70},optional_upgrades:[{beds:2,price_percentile:80}]}];
  render(<GoalOutlook result={r}/>);
  expect(screen.queryByRole('rowheader',{name:'Confusing home row'})).toBeNull();
  expect(screen.queryByText('Homes you can achieve')).toBeNull();
  expect(screen.queryByText('After the children leave')).toBeNull();
});

it('separates baseline outlook from small incremental impact and keeps critical event probabilities',()=>{
 const left=goal(1,null);left.useful.acceptable_probability=.6;
 const right=goal(.99,.01);right.useful.acceptable_probability=.5;right.useful.comparison=comparison();
 const view=render(<GoalOutlook result={receipt([oneCase([left])],[oneCase([right])])}/>);
 let row=screen.getByRole('rowheader',{name:/International family trips/}).closest('tr');
 expect(row.querySelectorAll('.goal-dot')[0].classList.contains('orange')).toBe(true);
 expect(row.querySelectorAll('.goal-dot')[1].classList.contains('green')).toBe(true);
 expect(row.textContent).toContain('Roughly the same');
 right.useful.kind='children';right.useful.comparison=comparison('tradeoff',{critical:true,worse_probability:.012,worse_probability_interval_95:[.006,.021]});
 view.rerender(<GoalOutlook result={receipt([oneCase([left])],[oneCase([right])])}/>);
 row=screen.getByRole('rowheader',{name:/International family trips/}).closest('tr');
 expect(row.textContent).toContain('1.2% of futures miss an additional college target');
 expect(row.textContent).not.toContain('fewer college educations');
});
