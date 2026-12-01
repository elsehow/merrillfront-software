import './native-check.css';

const money = value => new Intl.NumberFormat('en-CA', {style:'currency', currency:'CAD', maximumFractionDigits:0}).format(value);
const names = {planned_spending:'Planned spending', tpaw:'Full allowance'};

export default function NativeCheck({result, summary}) {
  const fx = result.cad_usd;
  return <>
    <section className="simple-intro"><h1>Room for <em>the life you want.</em></h1></section>
    {summary && <div className="native-check-observed"><span>Observed recurring spending</span><strong>{money(summary.recurringMonthlyUsd/fx)}/mo</strong></div>}
    {result.lives.map(life => {
      const cases = result.alternatives.map(a => ({...a.cases.find(c => c.life_id === life.id), id:a.id}));
      const planned = cases.find(c => c.id === 'planned_spending');
      const allowance = cases.find(c => c.id === 'tpaw');
      return <section className="native-check" key={life.id} aria-label={`Native Check: ${life.title}`}>
        <div className="simple-answer-context"><span>{life.title}</span><span>{result.paths_per_case.toLocaleString()} shared futures · native household accounting</span></div>
        <div className="native-check-budgets">{cases.map(c => <Opening key={c.id} data={c} fx={fx}/>)}</div>
        <Monthly planned={planned} allowance={allowance} fx={fx}/>
        <table className="native-check-goals"><caption>Goal scores · averages across simulated futures</caption>
          <thead><tr><th>Goal</th><th>Planned spending</th><th>Full allowance</th></tr></thead>
          <tbody>{planned.goals.map(g => <tr key={g.id}><th scope="row">{g.id.replaceAll('_',' ')}</th>{[g, allowance.goals.find(other => other.id === g.id)].map((goal,i) => <td key={i}><meter min="0" max="1" value={goal.score.mean} aria-label={`${g.id}: ${i===0?'planned spending':'full allowance'}`}/><span>{(goal.score.mean*100).toFixed(1)}%</span></td>)}</tr>)}</tbody>
        </table>
        <div className="native-check-shortfalls">{cases.map(c => <span key={c.id}>{names[c.id]}: {c.essential_shortfall_paths}/{c.paths} futures with any essential shortfall</span>)}</div>
      </section>;
    })}
    <details className="planner-details"><summary>Calculation receipt</summary><p>Assets dated {result.as_of}. Amounts in today’s CAD at {fx.toFixed(4)} USD/CAD. Opening budgets reflect the first simulated month, including any scheduled one-time costs. They are not guaranteed recurring allowances.</p><p className="receipt">{Object.entries(result.source_receipts).map(([mode,id]) => <span key={mode}>{names[mode]}: {id}<br/></span>)}</p></details>
  </>;
}

function Opening({data, fx}) {
  const opening = data.opening;
  const extra = opening.extra_after_scheduled_usd;
  return <div className="native-check-opening">
    <h2>{names[data.id]}</h2><span>Opening month · extra after scheduled costs</span>
    <strong className="simple-number">{extra ? money(extra.p50/fx) : '—'}</strong>
    {extra && extra.p10 !== extra.p90 && <span>{money(extra.p10/fx)} – {money(extra.p90/fx)} · middle 80%</span>}
    <span>{opening.funded_paths}/{data.paths} opening budgets fully funded</span>
    {opening.observed_paths !== data.paths && <span>{data.paths-opening.observed_paths} opening budgets unavailable</span>}
  </div>;
}

function Monthly({planned, allowance, fx}) {
  const rows = allowance.months;
  if (!rows.length) return null;
  const max = Math.max(1, ...rows.map(r => r.realized_flexible_usd.p90/fx), ...planned.months.map(r => r.realized_flexible_usd.p50/fx));
  const x = i => rows.length===1 ? 380 : 64 + i/(rows.length-1)*640;
  const y = value => 185 - value/fx/max*155;
  const line = (months,q) => months.map((r,i) => `${i?'L':'M'} ${x(i)} ${y(r.realized_flexible_usd[q])}`).join(' ');
  const band = line(rows,'p90') + [...rows].reverse().map((r,i) => ` L ${x(rows.length-1-i)} ${y(r.realized_flexible_usd.p10)}`).join('')+' Z';
  return <div className="native-check-monthly"><h2>Flexible spending</h2>
    <div className="native-check-legend"><span>Planned spending</span><span>Full allowance · median and middle 80%</span></div>
    <svg viewBox="0 0 730 230" role="img" aria-label="Monthly flexible spending under planned spending and the full allowance">
      <path d={band} fill="#dce5cf"/><path d={line(rows,'p50')} stroke="#476443" fill="none" strokeWidth="2"/>
      <path d={line(planned.months,'p50')} stroke="#8b8d83" fill="none" strokeWidth="2" strokeDasharray="6 4"/>
      <text x="0" y="27">{money(max)}</text><text x="20" y="187">$0</text>
      {[...new Set([0,Math.floor(rows.length/2),rows.length-1])].map(i => <text key={i} x={x(i)} y="212" textAnchor="middle">{rows[i].year}</text>)}
    </svg><span>Per month, among futures still alive at that month.</span>
  </div>;
}
