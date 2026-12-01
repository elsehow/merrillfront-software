import {useId} from 'react';

const usd=n=>new Intl.NumberFormat('en-US',{style:'currency',currency:'USD',maximumFractionDigits:0}).format(n);
const shares=n=>new Intl.NumberFormat('en-US',{maximumFractionDigits:4}).format(n);

// Display the exact broker basket; no scoring or proposal construction here.
export function tradeFlowRows(data) {
  const detail=(symbol,quantity)=>{
    const classes=Object.entries(data.recommendation.mandate.symbol_exposures?.[symbol] || {}).filter(([,w])=>w>0).map(([c])=>c);
    const labels={US:'US stocks',Bonds:'Bonds',Emerging:'Emerging stocks',Developed_Intl:'International stocks'};
    const asset=classes.length===1?labels[classes[0]]:null;
    return `${shares(quantity)} shares${asset?` · ${asset}`:''}`;
  };
  const groups=new Map();
  for(const sale of data.broker_review.sells) {
    const row=groups.get(sale.symbol) || {label:`Sell ${sale.symbol}`,symbol:sale.symbol,quantity:0,value:0};
    row.quantity+=sale.quantity; row.value+=sale.value_usd;
    groups.set(sale.symbol,row);
  }
  const sales=[...groups.values()].map(r=>({...r,detail:detail(r.symbol,r.quantity),kind:'sell'}));
  const buys=data.broker_review.buys.map(b=>({label:`Buy ${b.symbol}`,detail:detail(b.symbol,b.quantity),
    value:b.quantity*b.price_usd,kind:'buy'}));
  const fees=data.recommendation.selected_candidate.fees_usd ?? data.search.proposals.candidates.find(c=>c.id===data.recommendation.selected_candidate.id).fees_usd;
  const cashAfter=data.broker_review.cash_after_usd;
  const cashBefore=data.recommendation.feasibility?.hold.cash_usd ??
    cashAfter+buys.reduce((s,b)=>s+b.value,0)+fees-sales.reduce((s,b)=>s+b.value,0);
  const compact=rows=>rows.length<=4?rows:[...rows.slice(0,3),{
    label:`${rows.length-3} more securities`,detail:'See exact trades',
    kind:rows[0].kind,value:rows.slice(3).reduce((s,r)=>s+r.value,0)}];
  return {
    from:[...compact(sales),{label:'Cash now',value:cashBefore,kind:'cash'}],
    to:[...compact(buys),{label:'Cash left',value:cashAfter,kind:'cash',detail:`Minimum ${usd(data.recommendation.mandate.cash_minimum_usd)}`},
      {label:'Trading fees',value:fees,kind:'fee'}],
  };
}

// Allocation display only: native starting balances plus the exact reviewed basket.
export function tradeAllocation(data) {
  const {recommendation:r,broker_review:review}=data;
  const hold=r.feasibility?.hold;
  if(!hold?.allocation || !Number.isFinite(hold.cash_usd)) return null;
  const before={...hold.allocation};
  let after;
  if(r.selected_candidate.id===r.baseline_id && r.feasibility.baseline?.allocation) {
    after={...r.feasibility.baseline.allocation};
  } else {
    after={...before};
    const trades=[...review.sells.map(s=>[s.symbol,-s.value_usd]),
      ...review.buys.map(b=>[b.symbol,b.quantity*b.price_usd])];
    for(const [symbol,value] of trades) {
      const weights=r.mandate.symbol_exposures?.[symbol];
      if(!weights || Object.values(weights).some(w=>!Number.isFinite(w) || w<0) || Math.abs(Object.values(weights).reduce((s,w)=>s+w,0)-1)>1e-6) return null;
      for(const [asset,weight] of Object.entries(weights)) after[asset]=(after[asset] ?? 0)+value*weight;
    }
  }
  const mix=(allocation,cash)=>{
    const equity=['US','Developed_Intl','Emerging'];
    if(Object.keys(allocation).some(k=>k!=='Bonds' && !equity.includes(k))) return null;
    const amounts=[equity.reduce((s,k)=>s+(allocation[k] ?? 0),0),allocation.Bonds ?? 0,cash];
    if(amounts.some(n=>!Number.isFinite(n) || n<0)) return null;
    const total=amounts.reduce((s,n)=>s+n,0);
    return total>0?amounts.map(value=>({value,percent:100*value/total})):null;
  };
  const now=mix(before,hold.cash_usd),proposed=mix(after,review.cash_after_usd);
  return now && proposed?{now,proposed}:null;
}

const allocationNames=['Stocks','Bonds','Cash'];
const allocationClasses=['stocks','bonds','cash'];
const percent=n=>`${n.toFixed(2)}%`;
function AllocationChange({data}) {
  const allocation=tradeAllocation(data);
  if(!allocation) return null;
  return <section className="flow-allocation" aria-label="IBKR allocation before and after trades">
    <div className="flow-allocation-heading"><h3>IBKR allocation</h3><span>100% = stocks + bonds + cash</span></div>
    <div className="flow-allocation-bars">
      {[["Now",allocation.now],["After trades",allocation.proposed]].map(([label,mix])=><div className="flow-allocation-row" key={label}>
        <span>{label}</span>
        <div className="flow-allocation-track" role="img" aria-label={`${label}: ${mix.map((a,i)=>`${allocationNames[i]} ${percent(a.percent)}`).join(', ')}`}>
          {mix.map((a,i)=><div key={i} className={`allocation-${allocationClasses[i]}`} style={{width:`${a.percent}%`}} title={`${allocationNames[i]} ${percent(a.percent)} · ${usd(a.value)}`}/>)}
        </div>
      </div>)}
      <div className="flow-allocation-axis"><span>0%</span><span>50%</span><span>100%</span></div>
    </div>
    <div className="flow-allocation-values">
      {allocationNames.map((name,i)=><div key={name}>
        <span className="flow-allocation-key"><i className={`allocation-${allocationClasses[i]}`}/>{name}</span>
        <div>{percent(allocation.now[i].percent)} <span className="allocation-arrow">→</span> <strong>{percent(allocation.proposed[i].percent)}</strong></div>
        <small>{usd(allocation.now[i].value)} → {usd(allocation.proposed[i].value)}</small>
      </div>)}
    </div>
  </section>;
}

export default function TradeFlow({data}) {
  const id=useId().replaceAll(':','');
  const {from,to}=tradeFlowRows(data);
  const height=Math.max(from.length,to.length)*92+40;
  const cy=height/2;
  const y=(rows,i)=>40+(i+.5)*(height-40)/rows.length;
  return <div className="trade-flow">
    <div className="trade-flow-scroll">
      <svg viewBox={`0 0 920 ${height}`} role="img" aria-label="Proposed money flow: sales and existing cash to purchases, remaining cash and trading fees">
        <defs><marker id={`${id}-arrow`} viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M 0 0 L 10 5 L 0 10 z" fill="currentColor"/></marker></defs>
        <text x="0" y="18" className="flow-column">FROM</text>
        <text x="590" y="18" className="flow-column">TO</text>
        {from.map((r,i)=><path key={`in${i}`} className={`flow-line flow-${r.kind}`} d={`M 300 ${y(from,i)} C 375 ${y(from,i)},375 ${cy},445 ${cy}`}/>)}
        {to.map((r,i)=><path key={`out${i}`} className={`flow-line flow-${r.kind}`} markerEnd={`url(#${id}-arrow)`} d={`M 445 ${cy} C 515 ${cy},515 ${y(to,i)},565 ${y(to,i)}`}/>)}
        <circle cx="445" cy={cy} r="5" className="flow-hub"/>
        {from.map((r,i)=><g key={`source${i}`} transform={`translate(0,${y(from,i)})`}>
          <text y="-13" className={`flow-label flow-${r.kind}`}>{r.label}</text>
          <text x="280" y="-13" textAnchor="end" className="flow-amount">{usd(r.value)}</text>
          {r.detail && <text y="13" className="flow-detail">{r.detail}</text>}
        </g>)}
        {to.map((r,i)=><g key={`destination${i}`} transform={`translate(590,${y(to,i)})`}>
          <text y="-13" className={`flow-label flow-${r.kind}`}>{r.label}</text>
          <text x="330" y="-13" textAnchor="end" className="flow-amount">{usd(r.value)}</text>
          {r.detail && <text y="13" className="flow-detail">{r.detail}</text>}
        </g>)}
      </svg>
    </div>
    <AllocationChange data={data}/>
  </div>;
}
