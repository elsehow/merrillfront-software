// Synthetic native input catalogue and explicit server publication; no chooser.
import {buildTree, chainFor, selectedLives} from './fork-model.js';

export function fakePlan({current=91}={}) {
  const lives={settle:{title:'Settle',forecast_budget:{extra_monthly_usd:3000}},
    travel:{title:'Travel',forecast_budget:{extra_monthly_usd:5000}},
    study:{title:'Study',forecast_budget:{extra_monthly_usd:1000}}};
  const forks={root:{year:2040,parent:null,lives:['settle','travel','study'],source:'study'},
    later:{year:2045,parent:'root',lives:['settle','travel'],source:'settle'}};
  return {kind:'conditional_fork_inputs',schema_version:1,context_id:'synthetic-context',
    worlds_generated:0,recommendation_eligible:false,relative_risk_aversion:2,
    current_stock_percent:current,shares:{20:20,50:50,80:80,now:current},forks,lives,
    presentation:{forks:{root:{label:'',question:'Work or study?'},later:{label:'Keep working',question:'Settle or travel?'}}},
    accounts:[{name:'Example brokerage',owner:'example',account_type:'Taxable',balance_usd:1000,equity_usd:800,bond_usd:190,cash_usd:10}]};
}

export function fakePublication(plan,{selected=selectedLives(plan).sort(),share=80,choices={}}={}) {
  const tree=buildTree(plan), forks={};
  for (const node of Object.values(tree.forks)) {
    if (!node.leaves.some(l=>selected.includes(l.leaf))) {forks[node.fork]=null;continue;}
    const previous=node.parent ? forks[node.parent.fork].share : plan.current_stock_percent;
    const value=choices[node.fork] ?? (node.parent ? previous : share);
    forks[node.fork]={pick:String(value),share:value,previous,changed:value!==previous,forced:false,rows:[]};
  }
  const projection={context_id:plan.context_id,policy_id:'synthetic-policy',selected,forks,
    out:Object.fromEntries(selected.map(life=>[life,{ess:null,goal:null,detail:null,
      evidence:{kind:'native_opening_trajectories',candidate_id:'synthetic-basket'}}]))};
  const policy={status:'complete',context_id:plan.context_id,policy_id:projection.policy_id,selected,
    chains:Object.fromEntries(selected.map(life=>[life,chainFor(plan,projection,life)]))};
  return {context_id:plan.context_id,selection_id:'synthetic-selection',selected,recommendation_id:'synthetic-publication',
    household_stock_percent:share,conditional_policy:policy,policy_projection:projection,reason:'Published fixture'};
}
