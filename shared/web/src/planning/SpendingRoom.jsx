const money = n => new Intl.NumberFormat('en-CA', {style:'currency',currency:'CAD',maximumFractionDigits:0}).format(n);

export default function SpendingRoom({summary, budgetCad, fx, source, pending}) {
  const actual = summary ? summary.recurringMonthlyUsd / fx : null;
  const room = actual != null && budgetCad != null ? budgetCad - actual : null;
  const over = room != null && room < 0;
  const parts = summary ? [
    {id:'essential', label:'Essentials', amount:summary.essentialMonthlyUsd / fx},
    {id:'discretionary', label:'Discretionary', amount:summary.discretionaryMonthlyUsd / fx},
    ...(Math.abs(summary.unmodeledMonthlyUsd) > .005 ? [{id:'unclassified', label:'Unclassified', amount:summary.unmodeledMonthlyUsd / fx}] : []),
  ] : [];
  const scale = Math.max(actual ?? 0, budgetCad ?? 0);
  // Net refunds can make a category negative; keep the signed figures without
  // drawing a misleading positive segment for them.
  const canDraw = room != null && Number.isFinite(actual) && Number.isFinite(budgetCad) && scale > 0 && budgetCad >= 0 && parts.every(p => Number.isFinite(p.amount) && p.amount >= 0);
  const boundary = scale > 0 ? (over ? budgetCad : actual) / scale * 100 : 0;
  const markerAlign = boundary < 20 ? 'start' : boundary > 80 ? 'end' : 'middle';
  return <div className={`spending-room${over ? ' spending-over' : ''}`}>
    <div className="simple-output-grid">
      <div className="simple-output"><h2>Your current spending</h2><div className="simple-number">{actual != null ? money(actual) : '—'}<span className="number-unit">/mo</span></div></div>
      <div className="simple-output"><h2>{over ? 'Spending above the estimate' : 'Estimated additional room'}</h2><div className="simple-number spending-room-number">{room != null ? `${over ? '' : '+'}${money(Math.abs(room))}` : '—'}<span className="number-unit">/mo</span></div><p>{room != null ? over ? 'The gap between current spending and the plan allowance.' : 'Room above today’s spending. Future goals and spending adjust with markets.' : pending}</p></div>
    </div>
    {canDraw && <div className="spending-scale" role="img" aria-label={`Monthly spending in CAD: ${parts.map(p => `${p.label} ${money(p.amount)}`).join(', ')}. Current spending ${money(actual)}; estimated total allowance ${money(budgetCad)}; ${over ? 'above the estimate by' : 'additional room'} ${money(Math.abs(room))}.`}>
      <div className="spending-marker-row" aria-hidden="true"><span className={`spending-marker align-${markerAlign}`} style={{left:`${boundary}%`}}>{over ? 'Estimated allowance' : 'You are here'}</span></div>
      <div className="spending-track" aria-hidden="true">
        {parts.map(p => <span key={p.id} className={`spending-segment spending-${p.id}`} style={{width:`${p.amount / scale * 100}%`}}/>)}
        {!over && <span className="spending-segment spending-available" style={{width:`${room / scale * 100}%`}}/>}
        {over && <span className="spending-excess" style={{left:`${boundary}%`,width:`${-room / scale * 100}%`}}/>}
        <span className="spending-boundary" style={{left:`${boundary}%`}}/>
      </div>
      <div className="spending-axis" aria-hidden="true"><span>$0</span><span>{over ? 'Current spending' : 'Estimated total allowance'}<strong>{money(over ? actual : budgetCad)}<small>/mo</small></strong></span></div>
    </div>}
    {summary && <dl className="spending-split" aria-label="Current monthly spending breakdown">
      {parts.map(p => <div key={p.id}><dt><i className={`spending-${p.id}`}/>{p.label}</dt><dd>{money(p.amount)}</dd></div>)}
      {room != null && <div className="spending-room-key"><dt><i className={over ? 'spending-excess-key' : 'spending-available'}/>{over ? 'Above estimate' : 'Additional room'}</dt><dd>{money(Math.abs(room))}</dd></div>}
    </dl>}
    {room != null && <p className="spending-explanation">{over ? <>Estimated total allowance: <strong>{money(budgetCad)}/mo</strong>. </> : null}Uses the allowance for this life plan. The estimate adjusts with markets and life changes.</p>}
    <p className="spending-source">{source}</p>
  </div>;
}
