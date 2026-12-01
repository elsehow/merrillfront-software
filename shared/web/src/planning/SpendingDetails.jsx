import {useState} from 'react';
import {assignmentFromKey, assignmentKey} from './spending-model.js';

// Merrillfront SpendingTab's goal buckets and drag/drop category palette,
// adapted to Preact. Reads/writes the original mapping service, not a fork.
export default function SpendingDetails({obs, mapping, goals, fx, onSaved}) {
  const [saving, setSaving] = useState(false);
  const [message, setMessage] = useState('');
  const money = n => new Intl.NumberFormat('en-CA', {style:'currency', currency:'CAD', maximumFractionDigits:0}).format(n / fx);
  const buckets = [{id:'essential', label:'Essentials'},
    ...goals.map(g => ({id:`goal:${g.id}`, label:g.label || g.id.replaceAll('_',' '), goal:g})),
    ...Object.entries(mapping).filter(([,a]) => a && typeof a === 'object' && 'goal' in a && !goals.some(g => g.id === a.goal)).map(([,a]) => ({id:`goal:${a.goal}`, label:`${a.goal} · not in current plan`})),
    {id:'unmodeled', label:'Not in the plan'}, {id:'excluded', label:'Excluded · transfers, tax, cards'}]
    .filter((b,i,a) => a.findIndex(x => x.id === b.id) === i);
  async function assign(name, key) {
    if (saving || !obs.categories.some(c => c.name === name)) return;
    const next = {...mapping};
    const a = assignmentFromKey(key);
    if (a == null) delete next[name]; else next[name] = a;
    setSaving(true); setMessage('Saving to Merrillfront…');
    try {
      const response = await fetch('/api/planning/mapping', {method:'PUT', headers:{'Content-Type':'application/json'}, body:JSON.stringify({base:mapping, mapping:next})});
      const body = await response.json();
      if (!response.ok) throw new Error(body.error || 'Could not save mapping.');
      onSaved(body); setMessage('Saved to Merrillfront');
    } catch (e) { setMessage(e.message); }
    finally { setSaving(false); }
  }
  return <details className="planner-details spending-details">
    <summary>Where your spending goes <span>Shared with Merrillfront</span></summary>
    <p className="muted">Drag a category into a goal, or use its menu. Annual expenses such as travel stay in the monthly average; one-time goals are shown separately.</p>
    <p role="status" className="mapping-status">{message}</p>
    <div className="spending-buckets">
      {buckets.map(bucket => {
        const rows = obs.categories.filter(c => {
          const k = assignmentKey(mapping[c.name]);
          return k === bucket.id || (bucket.id === 'excluded' && k.startsWith('income:'));
        });
        const manual = obs.manual.filter(m => assignmentKey(m.assignment) === bucket.id).reduce((s,m) => s+m.ttm_usd,0);
        const total = rows.reduce((s,c) => s+c.ttm_usd,0)+manual;
        if (!rows.length && !manual && bucket.goal) return null;
        const oneTime = bucket.goal && bucket.goal.start_year === bucket.goal.end_year;
        return <section key={bucket.id} className="spending-bucket" onDragOver={e => e.preventDefault()} onDrop={e => {e.preventDefault(); assign(e.dataTransfer.getData('text/plain'), bucket.id);}}>
          <header><h3>{bucket.label}</h3><strong>{money(total/12)}<small>/mo{oneTime ? ' annualized' : ''}</small></strong></header>
          {oneTime && <p className="muted">One-time goal · {bucket.goal.start_year}. Excluded from the recurring-spending comparison.</p>}
          <div className="category-chips">{rows.map(c => <label className="category-chip" key={c.name} draggable={!saving} onDragStart={e => e.dataTransfer.setData('text/plain', c.name)}>
            <span>{c.name} <b>{money(c.ttm_usd/12)}</b></span>
            <select disabled={saving} aria-label={`Goal for ${c.name}`} value={assignmentKey(mapping[c.name])} onChange={e => assign(c.name, e.currentTarget.value)}>
              {assignmentKey(mapping[c.name]).startsWith('income:') && <option value={assignmentKey(mapping[c.name])}>Income assignment (excluded from spend)</option>}
              {buckets.map(b => <option key={b.id} value={b.id}>{b.label}</option>)}
            </select>
          </label>)}</div>
      {manual !== 0 && <p className="muted">Includes {money(manual/12)}/mo in manual estimates.</p>}
        </section>;
      })}
    </div>
    <details><summary>Spending source notes</summary>{obs.notes.map(n => <p key={n}>{n}</p>)}</details>
  </details>;
}
