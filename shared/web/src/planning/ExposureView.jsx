import {useEffect,useState} from 'react';
import './exposures.css';
const usd=n=>new Intl.NumberFormat('en-US',{style:'currency',currency:'USD',maximumFractionDigits:0}).format(n);
const percent=(n,total)=>(100*n/Math.max(1,total)).toFixed(2)+'%';
const channels=[['direct_usd','Direct stocks'],['funds_usd','Inside reported ETFs'],['assumed_vt_usd','Assumed VT']];

export default function ExposureView() {
  const [data,setData]=useState(null), [error,setError]=useState(''), [expanded,setExpanded]=useState(null);
  const [refreshing,setRefreshing]=useState(false),[refreshError,setRefreshError]=useState('');
  const [all,setAll]=useState(false),[retry,setRetry]=useState(0);
  useEffect(()=>{
    let live=true;
    const load=()=>fetch('/api/planning/exposures').then(async r=>{
      if(!r.ok) throw new Error('Household exposure data could not be loaded.');
      const d=await r.json();
      if(d.schema_version!==1 || !Array.isArray(d.companies)) throw new Error('Household exposure data is incomplete.');
      if(live){setData(d);setError('');}
      if(live && d.refresh_due){
        setRefreshing(true);
        try {
          const response=await fetch('/api/planning/exposures/refresh',{method:'POST'});
          if(!response.ok) throw new Error('Refresh could not finish. Previous snapshots are still shown.');
          const outcome=await response.json();
          if(live && !outcome.running) setRetry(n=>n+1);
        } catch(e){if(live)setRefreshError(e.message);}
        finally{if(live)setRefreshing(false);}
      }
    }).catch(e=>{if(live)setError(e.message);});
    load();
    const timer=setInterval(load,60*60*1000);
    return()=>{live=false;clearInterval(timer);};
  },[retry]);
  if(error) return <section className="exposure-view"><p role="alert">{error} <button onClick={()=>setRetry(n=>n+1)}>Retry</button></p></section>;
  if(!data) return <section className="exposure-view"><p role="status">Loading household company exposures…</p></section>;
  const maximum=data.companies[0]?.total_usd||1;
  const companies=data.companies.slice(0,all?50:12);
  return <section className="exposure-view" aria-label="Household company exposures">
    <span className="allocation-kicker">Across all accounts · current holdings estimate</span>
    <h2>The companies <em>you own.</em></h2>
    <button className="exposure-more" disabled={refreshing} onClick={async()=>{
      setRefreshing(true);setRefreshError('');
      try {
        const response=await fetch('/api/planning/exposures/refresh',{method:'POST'});
        if(!response.ok) throw new Error('Refresh could not finish. Previous snapshots are still shown.');
        const outcome=await response.json();
        if(outcome.running) setRefreshError('A refresh is already running. The source check will update when it finishes.');
        else setRetry(n=>n+1);
      } catch(e){setRefreshError(e.message);}
      finally{setRefreshing(false);}
    }}>{refreshing?'Checking fund providers…':'Refresh fund holdings'}</button>
    {refreshing && <p role="status" className="exposure-footnote">Checking public fund files. Previous dated exposures stay visible while the refresh runs.</p>}
    {refreshError && <p role="alert" className="exposure-warning">{refreshError}</p>}
    <p className="exposure-intro">Direct stocks and the same companies inside your funds, added together. Click a company to see where the exposure comes from.</p>
    {data.warnings.length>0 && <div role="alert" className="exposure-warning"><strong>Holdings freshness warning</strong><ul>{data.warnings.map(w=><li key={w}>{w}</li>)}</ul><p>Last valid snapshots remain visible. Refresh the fund sources before relying on these exposures.</p></div>}
    <div className="exposure-coverage">
      <div><strong>{percent(data.mapped_usd,data.equity_usd)}</strong><span>of stock allocation mapped</span></div>
      <div><strong>{usd(data.unresolved_usd)}</strong><span>not attributed to a company</span></div>
      <div><strong>{usd(data.assumed_equity_usd)}</strong><span>modeled as VT by your instruction</span></div>
    </div>
    <div className="exposure-legend">{channels.map(([key,label])=><span key={key}><i className={key}/>{label}</span>)}</div>
    <div className="exposure-column-labels"><span>Company</span><span>Share of household stocks · USD</span></div>
    <div className="exposure-chart">
      {companies.map(c=><div key={c.id}>
        <button className="exposure-row" aria-expanded={expanded===c.id} onClick={()=>setExpanded(expanded===c.id?null:c.id)}>
          <span className="exposure-name">{c.name}</span>
          <span className="exposure-bar" aria-hidden="true">{channels.map(([key])=><i key={key} className={key} style={{width:(100*c[key]/maximum)+'%'}}/>)}</span>
          <span className="exposure-value">{percent(c.total_usd,data.equity_usd)}<small>{usd(c.total_usd)}</small></span>
        </button>
        {expanded===c.id && <div className="exposure-breakdown">
          {channels.map(([key,label])=><span key={key}>{label}: <strong>{usd(c[key])}</strong></span>)}
          <ul>{c.contributions.map((r,i)=><li key={i}>{r.account} · {r.symbol}: {usd(r.value_usd)}{r.identity!=='identifier'?' · estimated identity match':''}</li>)}</ul>
        </div>}
      </div>)}
    </div>
    {data.companies.length>12 && <button className="exposure-more" onClick={()=>setAll(!all)}>{all?'Show top 12':'Show top 50'}</button>}
    <p className="exposure-footnote">Percentages use all household stocks ({usd(data.equity_usd)}), including the unattributed portion. Cash and bonds stay outside this chart. These are exposures, not a diversification benefit or a return forecast.</p>
    <details className="exposure-details"><summary>Source dates, assumptions and coverage</summary>
      <p>IBKR: {data.reports.map(r=>`${r.account} · ${r.as_of}`).join('; ')}. Other account balances and mixes use the saved plan ({data.plan_date}). Their equity portions are assumed to be VT as instructed on {data.policy.assumed_on}; this is not a holdings report.</p>
      <ul>{data.account_sources.filter(a=>a.kind==='assumed').map(a=><li key={a.account}>{a.account}: {usd(a.equity_usd)} assumed {a.symbol}</li>)}</ul>
      <p>Fund weights are used as published, without inflating known holdings to cover missing data. Identifier links combine share classes where supported. {usd(data.inferred_identity_usd)} uses estimated, unambiguous ticker-and-country matches. Ultimate-parent and ADR links are incomplete; company totals can be understated.</p>
      <p>Warnings begin after {data.policy.max_checked_age_days} days without a successful check, {data.policy.max_holdings_age_days.ishares} days for daily files, or {data.policy.max_holdings_age_days.vanguard} days for monthly files. Optimize checks automatically when the last successful refresh is over a week old. Failed sources retry at most once per day automatically. Downloading an old file does not reset its holdings age. Checked against {data.as_of}.</p>
      <div className="allocation-table-scroll"><table><thead><tr><th>Fund</th><th>Holdings date</th><th>Last checked</th><th>Status</th></tr></thead><tbody>{data.sources.map(s=><tr key={s.symbol}><th><a href={s.page} target="_blank" rel="noreferrer">{s.symbol}</a></th><td>{s.as_of||'Unavailable'}</td><td>{s.checked_on||'Never'}</td><td>{s.warnings.length?s.warnings.join('; '):'Within freshness limits'}</td></tr>)}</tbody></table></div>
      <h3>Unattributed exposure</h3><ul>{data.gaps.map((g,i)=><li key={i}>{g.account} · {g.symbol||'stocks'}: {usd(g.value_usd)} — {g.reason}</li>)}</ul>
    </details>
  </section>;
}
