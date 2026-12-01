import TradeFlow from './TradeFlow.jsx';

const usd=n=>new Intl.NumberFormat('en-US',{style:'currency',currency:'USD',maximumFractionDigits:0}).format(n);

/** Display exact trades retained by the optional lifetime study. */
export default function JointRecommendation({data,onRefresh}) {
  const {publication,review,broker_review:broker}=data;
  const params=new URLSearchParams({plan_id:review.plan_id,allocation_id:data.allocation_id});
  return <section className="trade-recommendation" aria-label="Household trade study">
    <div className="trade-heading"><div><span className="allocation-kicker">IBKR · USD</span><h2>Trades in this lifetime study</h2></div>
      <button onClick={onRefresh}>Refresh study</button></div>
    <TradeFlow data={data.flow}/>
    <details><summary>Exact trades in the study</summary>
      <table><thead><tr><th>Trade</th><th>Security</th><th>Shares</th><th>US gain / loss</th></tr></thead><tbody>
        {broker.sells.map((s,i)=><tr key={`s${i}`}><td>Sell · lot {s.lot+1}</td><td>{s.symbol}</td><td>{s.quantity}</td><td>{usd(s.gain_usd)}</td></tr>)}
        {broker.buys.map((b,i)=><tr key={`b${i}`}><td>Buy</td><td>{b.symbol}</td><td>{b.quantity}</td><td>—</td></tr>)}
      </tbody></table>
      {review.export_blockers.length>0 && <div className="trade-warning" role="alert"><strong>Export issues</strong><ul>{review.export_blockers.map(x=><li key={x}>{x}</li>)}</ul></div>}
      <div className="trade-downloads"><a href={`/api/planning/trades/review?${params}`}>Download review + lots</a>
      </div>
      <p className="trade-receipt">Recommendation {publication.content_sha256}<br/>Policy {publication.policy.policy_id}</p>
    </details>
  </section>;
}
