import {expect,it} from 'vitest';
import {tradeFlowRows,tradeAllocation} from './TradeFlow.jsx';

it('combines lots without losing dollars or shares and accounts for all cash',()=>{
  const rows=tradeFlowRows({
    recommendation:{selected_candidate:{id:'baseline',fees_usd:1},mandate:{cash_minimum_usd:50},feasibility:{hold:{cash_usd:100}}},
    broker_review:{sells:[{symbol:'AAA',quantity:2,value_usd:40},{symbol:'AAA',quantity:3,value_usd:60}],
      buys:[{symbol:'BBB',quantity:6,price_usd:20}],cash_after_usd:79},
  });
  expect(rows.from[0]).toMatchObject({label:'Sell AAA',detail:'5 shares',value:100});
  expect(rows.to[0]).toMatchObject({label:'Buy BBB',detail:'6 shares',value:120});
  expect(rows.to[1]).toMatchObject({label:'Cash left',value:79,detail:'Minimum $50'});
  expect(rows.from.reduce((s,r)=>s+r.value,0)).toBe(rows.to.reduce((s,r)=>s+r.value,0));
});

it('keeps allocation changes tied to the selected reviewed trades, including cash and fees',()=>{
  const data={recommendation:{selected_candidate:{id:'harvest'},baseline_id:'baseline',
    feasibility:{hold:{allocation:{US:800,Bonds:100},cash_usd:100},baseline:{allocation:{US:750,Bonds:240}}},
    mandate:{symbol_exposures:{AAA:{US:1},BND:{Bonds:1}}}},
    broker_review:{sells:[{symbol:'AAA',value_usd:50}],buys:[{symbol:'BND',quantity:10,price_usd:10}],cash_after_usd:49}};
  const allocation=tradeAllocation(data);
  expect(allocation.now.map(a=>a.value)).toEqual([800,100,100]);
  expect(allocation.proposed.map(a=>a.value)).toEqual([750,200,49]);
  expect(allocation.proposed.reduce((s,a)=>s+a.percent,0)).toBeCloseTo(100);
  delete data.recommendation.mandate.symbol_exposures.BND;
  expect(tradeAllocation(data)).toBeNull();
});
