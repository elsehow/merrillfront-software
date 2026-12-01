import {expect,it} from 'vitest';
import {buildTree,chainFor,describe,planMatches,pendingPlan,publishedPolicy,recommendation,selectedLives} from './fork-model.js';
import {fakePlan,fakePublication} from './forkFixture.js';

it('lays out the declared invented tree without a fixed family or calendar',()=>{
  const plan=fakePlan(),tree=buildTree(plan);
  expect(tree.leaves).toHaveLength(3);
  expect(Object.keys(tree.forks)).toHaveLength(2);
  expect(tree.forks.later.leaves.map(l=>l.leaf)).toEqual(['settle','travel']);
  expect(describe('study',plan)).toBe('Study');
});

it('requires a native zero-world catalogue and rejects old preview authority',()=>{
  const plan=fakePlan();
  expect(planMatches(plan)).toBe(true);
  for (const changed of [{kind:'tpaw_fork_plan',paths_per_case:1000}, {worlds_generated:1},
    {recommendation_eligible:true},{schema_version:2},{lives:{}},
    {forks:{...plan.forks,later:{...plan.forks.later,year:2039}}}]) expect(planMatches({...plan,...changed})).toBe(false);
});

it('selection without publication never calculates an allocation',()=>{
  const plan=fakePlan(),removed=new Set(['study']);
  const pending=pendingPlan(plan,removed);
  expect(recommendation(pending,buildTree(plan))).toBeNull();
  expect(Object.values(pending.forks).every(f=>f===null)).toBe(true);
  expect(Object.keys(pending.out)).toHaveLength(2);
  expect(chainFor(plan,pending,'study')).toBeNull();
  expect(publishedPolicy(plan,selectedLives(plan),{})).toBeNull();
});

it('renders the exact published schedule without anchoring it to current holdings',()=>{
  const plan=fakePlan(),target=fakePublication(plan,{share:80,choices:{later:60}});
  const accepted=publishedPolicy(plan,target.selected,target);
  expect(accepted.solved).toBe(target.policy_projection);
  expect(recommendation(accepted.solved,buildTree(plan))).toMatchObject({share:80,previous:91,
    changes:[{fork:'later',share:60,previous:80}]});
  const chain=chainFor(plan,accepted.solved,'travel');
  expect(chain.map(s=>s.held_stock)).toEqual([.8,.6]);
  expect(chain).toEqual(target.conditional_policy.chains.travel);
});

it('a different selection or context cannot inherit a publication',()=>{
  const plan=fakePlan(),target=fakePublication(plan);
  expect(publishedPolicy(plan,target.selected.slice(1),target).error).toBeTruthy();
  expect(publishedPolicy({...plan,context_id:'changed'},target.selected,target).error).toBeTruthy();
  expect(publishedPolicy(plan,target.selected,{...target,household_stock_percent:70}).error).toBeTruthy();
});

it('orders selected lives by their declared forecast allowance',()=>{
  const plan=fakePlan();
  expect(selectedLives(plan)[0]).toBe('study');
  expect(selectedLives(plan,new Set(['study','settle']))[0]).toBe('travel');
});
