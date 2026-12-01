import {useEffect,useState} from 'react';
import './allocation.css';
import NativeSearch from './NativeSearch.jsx';

const money = (n,currency='USD') => `${currency === 'CAD' ? 'CA' : 'US'}$${Math.round(n).toLocaleString('en-US')}`;
const pct = (n,total) => `${(100*n/Math.max(1,total)).toFixed(1)}%`;
const sum = (as,key) => as.reduce((s,a) => s+a[key],0);

function Mix({stocks,bonds,cash,total}) {
  return <div className="account-mix">
    <div className="account-mix-bar" aria-hidden="true">
      <i className="stocks" style={{width:pct(stocks,total)}}/><i className="bonds" style={{width:pct(bonds,total)}}/><i className="cash" style={{width:pct(cash,total)}}/>
    </div>
    <div className="account-mix-labels"><span>Stocks {pct(stocks,total)}</span><span>Bonds {pct(bonds,total)}</span><span>Cash {pct(cash,total)}</span></div>
  </div>;
}

export default function AllocationTab({plan,target={reason:"Refresh Plan to connect current household holdings."},onRefreshPlan}) {
  const [accounts,setAccounts] = useState(null);
  const [error,setError] = useState('');
  const [retry,setRetry] = useState(0);
  useEffect(() => {
    let live=true;
    (plan?.accounts ? Promise.resolve({ok:true,json:async()=>({accounts:plan.accounts})}) : fetch('/api/plan-view')).then(async r => {
      if(!r.ok) throw new Error('Could not load the accounts.');
      const d=await r.json();
      if(!Array.isArray(d.accounts) || !d.accounts.length || d.accounts.some(a =>
        !a.name || ['balance_usd','equity_usd','bond_usd','cash_usd'].some(k => !Number.isFinite(a[k]) || a[k]<0)))
        throw new Error('The account balances are incomplete.');
      if(live) {setAccounts(d.accounts);setError('');}
    }).catch(e=>{if(live)setError(e.message);});
    return()=>{live=false;};
  },[retry,plan]);
  if(error) return <p role="alert">{error} <button onClick={()=>setRetry(n=>n+1)}>Retry</button></p>;
  if(!accounts) return <p role="status">Loading the accounts…</p>;
  const owners=[...new Set(accounts.map(a=>a.owner))];
  const total=sum(accounts,'balance_usd');
  return <div className="allocation-tab">
    <section className="simple-intro"><h1>Where to hold <em>what.</em></h1>
      <p>The stock, bond and cash mix in each account, and what that leaves for IBKR.</p>
    </section>
    <section className="ibkr-target" aria-label="IBKR allocation target">
      <div><span className="allocation-kicker">IBKR Taxable · target</span>
        {target.reason ? <p role="status">{target.reason} <button onClick={onRefreshPlan}>Refresh Plan</button></p> : <>
          <h2>{target.stockPercent.toFixed(1)}% stocks <span>/</span> {target.bondPercent.toFixed(1)}% bonds</h2>
          <p className="allocation-amounts">{money(target.stock)} stocks · {money(target.bond)} bonds</p>
          <p>{Math.abs(target.delta)<Math.min(500,.001*target.total) ? 'Your stock holdings are already on target.' : `${target.delta>0 ? 'Increase' : 'Reduce'} stocks by about ${money(Math.abs(target.delta))}, offset by bonds.`}</p>
          {target.cashToDeploy>1 && <p>Deploy about {money(target.cashToDeploy)} of current cash, with the stock adjustment above and the remainder going to bonds.</p>}
        </>}
      </div>
      {!target.reason && <p className="allocation-explanation">Uses Plan’s {target.household_stock_percent.toFixed(1)}% stock share of spendable wealth. Percentages exclude the cash reserve. Other accounts stay as shown, and IBKR keeps {money(target.cash)} cash, from ibkr-transition’s configured minimum. Retirement holdings and the opening tax reserve are outside the spendable pool.</p>}
    </section>
    <section className="allocation-household" aria-label="Household allocation">
      <div><span className="allocation-kicker">All accounts</span><strong>{money(total)}</strong></div>
      <Mix stocks={sum(accounts,'equity_usd')} bonds={sum(accounts,'bond_usd')} cash={sum(accounts,'cash_usd')} total={total}/>
    </section>
    <p className="allocation-note">IBKR uses exported holdings. Other account mixes use the plan’s saved estimates. Amounts below are US dollars; Canadian balances are also shown in their native currency.</p>
    {plan && <NativeSearch key={JSON.stringify([plan.context_id,target.selection_id])} contextId={plan.context_id}
          selectionId={target.selection_id} selected={target.selected} recommendationId={target.recommendation_id}
          allocationId={target.allocation_id}/>}
    {owners.map(owner=><section className="allocation-owner" key={owner}>
      <h2>{owner.charAt(0).toUpperCase()+owner.slice(1)}</h2>
      <div className="allocation-table-scroll"><table><thead><tr><th>Account</th><th>Stocks</th><th>Bonds</th><th>Cash</th><th>Mix</th></tr></thead>
        <tbody>{accounts.filter(a=>a.owner===owner).sort((a,b)=>b.balance_usd-a.balance_usd).map(a=><tr key={a.name} className={a.name==='IBKR Taxable'?'ibkr-row':''}>
          <th scope="row">{a.name}<small>{a.account_type} · {a.native_balance!=null?money(a.native_balance,'CAD'):money(a.balance_usd)}</small></th>
          <td>{money(a.equity_usd)}</td><td>{money(a.bond_usd)}</td><td>{money(a.cash_usd)}</td>
          <td><Mix stocks={a.equity_usd} bonds={a.bond_usd} cash={a.cash_usd} total={a.balance_usd}/></td>
        </tr>)}</tbody></table></div>
    </section>)}
    <p className="allocation-note">This is an allocation guide with other accounts held fixed. It does not choose tax lots or place trades.</p>
  </div>;
}
