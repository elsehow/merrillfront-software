import {describe,it,expect} from 'vitest';
import {rollupTotals,spendingSummary,receiptMatches,selectedIds} from './spending-model.js';

describe('shared Merrillfront spending semantics', () => {
  it('crosses all independent life decisions without tying housing to retirement', () => {
    const ids = selectedIds([2027,2037,2047],['rent','house'],[1,2,3]);
    expect(ids).toHaveLength(18);
    expect(new Set(ids).size).toBe(18);
    expect(ids).toContain('work2027housekids2');
    expect(ids).toContain('work2047housekids2');
    expect(selectedIds([2047],['house','rent'],[2])).toEqual(['work2047housekids2','work2047rentkids2']);
  });
  it('uses live mappings, preserves manual assignments, and excludes income targets', () => {
    const totals = rollupTotals([
      {name:'Food',ttm_usd:1200,assignment:'unmodeled'},
      {name:'Transfer',ttm_usd:9000}, {name:'Misdrag',ttm_usd:50},
    ], [{assignment:{goal:'luxe'},ttm_usd:6000}], {Food:'essential',Misdrag:{income:'salary'}});
    expect(totals).toEqual({essential_usd:1200,unmodeled_usd:0,excluded_usd:9050,goals:[{id:'luxe',ttm_usd:6000}]});
  });
  it('separates one-time goals but includes annual travel in the monthly pace', () => {
    const obs = {window_start:'2026-01-01',window_end:'2026-08-31',manual:[],categories:[
      {name:'Move',ttm_usd:36000},{name:'Travel',ttm_usd:12000},{name:'Unknown',ttm_usd:2400}]};
    const goals = [{id:'move',start_year:2026,end_year:2026},{id:'travel',start_year:2026,end_year:2050,cadence:'annual'}];
    const summary = spendingSummary(obs,{Move:{goal:'move'},Travel:{goal:'travel'},Unknown:'unmodeled'},goals);
    expect(summary.recurringMonthlyUsd).toBe(1200);
    expect(summary.oneTimeActualUsd).toBe(24000);
    expect(summary.months).toBe(8);
    expect(summary.discretionaryMonthlyUsd).toBe(1000);
    expect(summary.unmodeledMonthlyUsd).toBe(200);
    expect(summary.essentialMonthlyUsd + summary.discretionaryMonthlyUsd + summary.unmodeledMonthlyUsd).toBe(summary.recurringMonthlyUsd);
  });
  it('rejects legacy preview receipts regardless of matching selected lives', () => {
    expect(receiptMatches({kind:'tpaw_plan_comparison',goal_reporting_version:7,paths_per_case:1000,relative_risk_aversion:0.79,selected:['b','a'],alternatives:['tpaw','planned_spending'].map(id => ({id,cases:[{life_id:'a'},{life_id:'b'}]}))},['a','b'])).toBe(false);
    expect(receiptMatches({kind:'tpaw_plan_comparison',goal_reporting_version:7,paths_per_case:1000,relative_risk_aversion:0.79,selected:['a']},['b'])).toBe(false);
  });
});

it('rejects the old slider-score-as-RRA receipt', () => {
  expect(receiptMatches({kind:'tpaw_plan_comparison',goal_reporting_version:7,paths_per_case:1000,relative_risk_aversion:21,selected:['a']},['a'])).toBe(false);
  expect(receiptMatches({kind:'tpaw_plan_comparison',goal_reporting_version:7,paths_per_case:1000,risk_aversion:21,selected:['a']},['a'])).toBe(false);
});

it('rejects receipts without goal reporting from the previous gift snapshot', () => {
  expect(receiptMatches({kind:'tpaw_plan_comparison',paths_per_case:1000,relative_risk_aversion:0.79,selected:['a']},['a'])).toBe(false);
});

it('rejects receipts that score goals without the additional spending budget', () => {
  expect(receiptMatches({kind:'tpaw_plan_comparison',goal_reporting_version:1,paths_per_case:1000,relative_risk_aversion:0.79,selected:['a']},['a'])).toBe(false);
});

it('rejects receipts with the previous staggered gift dates', () => {
  expect(receiptMatches({kind:'tpaw_plan_comparison',goal_reporting_version:2,paths_per_case:1000,relative_risk_aversion:0.79,selected:['a']},['a'])).toBe(false);
});


it('rejects a missing spending trajectory and a one-sided life set', () => {
  const value={kind:'tpaw_plan_comparison',goal_reporting_version:7,paths_per_case:1000,relative_risk_aversion:.79,selected:['a'],alternatives:[{id:'tpaw',cases:[{life_id:'a'}]}]};
  expect(receiptMatches(value,['a'])).toBe(false);
  value.alternatives.push({id:'planned_spending',cases:[{life_id:'b'}]});
  expect(receiptMatches(value,['a'])).toBe(false);
});
