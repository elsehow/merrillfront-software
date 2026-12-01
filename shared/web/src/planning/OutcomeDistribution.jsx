import {useState} from 'react';

const pct = n => `${new Intl.NumberFormat('en-US',{maximumFractionDigits:1}).format(n*100)}%`;
const trajectories=[{id:'planned',label:'Current trajectory',color:'#526f43'}, {id:'allowance',label:'If we spend the allowance',color:'#b58735'}];
export default function OutcomeDistribution({pairs,format,unit,title,axisLabel="Full target"}) {
  const [chosen,setChosen] = useState('');
  const pair = pairs.find(p => p.id === chosen) || pairs[0];
  if (!pair?.planned?.histogram || !pair?.allowance?.histogram) return <p className="muted">Distribution unavailable for this outcome.</p>;
  const h=pair.planned.histogram;
  const peak=Math.max(1e-9,...trajectories.flatMap(t => pair[t.id].histogram.bins.map(b => b.count/pair[t.id].histogram.samples)));
  const position=value => 100*(value-h.min)/(h.max-h.min || 1);
  return <div className="outcome-distribution" aria-label={`${title}: outcome distribution comparison`}>
    <div className="distribution-controls">{pairs.length > 1 ? <label>Plan shown <select aria-label={`Plan for ${title} distributions`} value={pair.id} onChange={e => setChosen(e.currentTarget.value)}>{pairs.map(p => <option key={p.id} value={p.id}>{p.label}</option>)}</select></label> : <span>{pair.label}</span>}<span>{pair.planned.histogram.samples.toLocaleString()} matching futures</span></div>
    <figure className="distribution-bars" aria-label={`${title}: current and allowance likelihood bars in ${unit || 'dollars'}`}>
      {trajectories.map(t => {
        const data=pair[t.id], histogram=data.histogram;
        return <div className="distribution-bar-row" key={t.id} data-trajectory={t.id} style={{'--trajectory-color':t.color}}>
          <div className="distribution-bar-label"><span><i/>{t.label}</span><strong><small>Expected </small>{format(data.expected)} <small>{unit}</small></strong></div>
          <div className="distribution-track" role="img" aria-label={`${t.label}: outcome likelihood from ${format(h.min)} to ${format(h.max)} ${unit}; expected ${format(data.expected)} ${unit}`}>
            {histogram.bins.filter(b => b.count>0).map((b,i) => {
              const point=b.low===b.high;
              const label=point ? format(b.low) : `${format(b.low)}–${format(b.high)}`;
              const chance=b.count/histogram.samples;
              // Both rows use the same probability-to-shade scale; square-root
              // contrast keeps uncommon outcomes visible. Opacity
              // encodes frequency in a common bin, not cumulative funding odds.
              return <span key={i} className={`distribution-band${point ? ' point-outcome' : ''}`} style={{left:`${position(b.low)}%`,width:point ? '3px' : `${position(b.high)-position(b.low)}%`,'--likelihood':Math.sqrt(chance/peak)}} tabIndex="0" role="img" aria-label={`${t.label}: ${label} ${unit}, ${pct(chance)} of futures`} title={`${label} ${unit} · ${histogram.samples.toLocaleString()} futures: ${b.count} (${pct(chance)})`}/>;
            })}
            <i className="distribution-expected" style={{left:`${position(data.expected)}%`}} title={`Expected: ${format(data.expected)} ${unit}`} aria-label={`Expected: ${format(data.expected)} ${unit}`}/>
          </div>
        </div>;
      })}
      <div className="distribution-axis"><span>{format(h.min)}</span><span>{axisLabel} · {format(h.max)} {unit}</span></div>
      <figcaption className="distribution-scale"><span className="likelihood-key" aria-hidden="true">{[.08,.25,.5,.75,1].map(opacity => <i key={opacity} style={{opacity}}/>)}</span><span>Less likely → more likely</span><span className="expected-legend"><i/>Expected outcome</span></figcaption>
    </figure>
  </div>;
}
