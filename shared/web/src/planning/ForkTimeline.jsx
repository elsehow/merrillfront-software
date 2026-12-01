import {Fragment, useState} from 'react';
import {describe} from './fork-model.js';
import './forks.css';

// Essentials at risk: the chance some year's essentials fall short. Draft bands
// until the household sets its own limits (ADR 0134).
export const BANDS = [
  {key: 'good', below: 0.5, label: 'Under 0.5%'},
  {key: 'warning', below: 2, label: '0.5–2%'},
  {key: 'serious', below: 10, label: '2–10%'},
  {key: 'critical', below: Infinity, label: '10% or more'},
];
export const band = ess => Number.isFinite(ess) ? BANDS.find(b => ess < b.below).key : 'off';

const HEAD = 48, ROW = 34, LEAF_X = 800, WIDTH = 800;
const pct = (v, digits = 1) => Number.isFinite(v) ? `${v.toFixed(digits)}%` : '—';
const shareText = v => `${Math.round(v)}%`;
const usd = n => `US${new Intl.NumberFormat('en-US', {style:'currency',currency:'USD',notation:'compact',minimumFractionDigits:0,maximumFractionDigits:2}).format(n)}`;
const ordinal = n => `${n}${n % 100 >= 11 && n % 100 <= 13 ? 'th' : ({1:'st',2:'nd',3:'rd'}[n % 10] || 'th')}`;
const TIP_WIDTH = 470;
// Beside the row, towards the tree; below it when there is no room to the left.
function tipPlace(rect) {
  const width = Math.min(TIP_WIDTH, window.innerWidth - 24), left = rect.left - width - 14;
  if (left < 8) return {left: Math.max(12, Math.min(rect.left, window.innerWidth - width - 12)), top: rect.bottom + 8};
  return rect.top > window.innerHeight / 2 ? {left, bottom: Math.max(8, window.innerHeight - rect.bottom - 10)} : {left, top: Math.max(8, rect.top - 10)};
}

function Glyph({kind}) {
  const fill = `var(--fork-${kind})`;
  return <svg className="fork-glyph" viewBox="0 0 12 12" aria-hidden="true">
    {kind === 'good' && <circle cx="6" cy="6" r="5" fill={fill}/>}
    {kind === 'warning' && <path d="M6 1 L11.2 10.6 H0.8 Z" fill={fill}/>}
    {kind === 'serious' && <path d="M6 0.6 L11.4 6 L6 11.4 L0.6 6 Z" fill={fill}/>}
    {kind === 'critical' && <rect x="1" y="1" width="10" height="10" rx="1.5" fill={fill}/>}
    {kind === 'off' && <circle cx="6" cy="6" r="4" fill="none" stroke="var(--fork-off)" strokeWidth="1.5"/>}
  </svg>;
}

function Home({home}) {
  return <td><b>{home.beds} bedrooms · {home.tenure === 'own' ? 'own' : 'rent'}</b>
    <small>{ordinal(home.price_percentile)} price percentile · {pct(100 * home.likelihood, 0)} of futures</small>
    {home.buy > 0 && <small>Buys in {pct(100 * home.buy, 0)} of futures</small>}</td>;
}

/** A path's hover card: its gift and homes on the current trajectory and if the allowance is spent. */
function PathTip({plan, id, outcome, shares, pending, style}) {
  const detail = outcome?.detail;
  return <div className="fork-tip" role="tooltip" id="fork-tip" style={style}>
    <strong>{describe(id,plan)}</strong>
    {!outcome ? <span className="fork-tip-shares">Not selected. Click to select it again.</span> : <>
      <span className="fork-tip-shares">{pending ? 'Not evaluated' : `Stocks ${shares}, then this path’s own plan`}</span>
      {detail && <table>
        <thead><tr><td/><th scope="col">CURRENT TRAJECTORY</th><th scope="col">SPEND THE ALLOWANCE</th></tr></thead>
        <tbody>
          {detail.gift && <tr><th scope="row">Gift per child<small>{detail.gift.year}, expected</small></th><td><b>{usd(detail.gift.planned)}</b></td><td><b>{usd(detail.gift.allowance)}</b></td></tr>}
          {detail.homes.map(h => <tr key={h.phase}><th scope="row">{h.phase === 'family' ? 'Family home' : 'After the children leave'}<small>{h.start_year}–{h.end_year}</small></th><Home home={h.planned}/><Home home={h.allowance}/></tr>)}
        </tbody>
      </table>}
      <p className="fork-tip-foot">Essentials at risk {pct(outcome.ess)} · {outcome.evidence ? 'cash goals funded' : 'goals funded'} {pct(outcome.goal, 0)}. {detail?.homes?.length > 0 && 'Each home is the most likely choice at move-in. '}Click the path to unselect it.</p>
    </>}
  </div>;
}

function place(tree,FORK_X) {
  const at = new Map();
  (function walk(node) {
    if (node.leaf) { at.set(node, {x: LEAF_X, y: HEAD + ROW / 2 + node.row * ROW}); return; }
    node.kids.forEach(([, child]) => walk(child));
    at.set(node, {x: FORK_X[node.year], y: node.kids.reduce((sum, [, child]) => sum + at.get(child).y, 0) / node.kids.length});
  })(tree.root);
  return at;
}

/**
 * The forking timeline: every path starts selected; clicking a branch or a path
 * unselects it and everything beyond it. `onToggle(ids, select)` reports the
 * lives to select or unselect.
 */
export default function ForkTimeline({plan, tree, solved, removed, onToggle}) {
  const years=[...new Set(Object.values(tree.forks).map(n=>n.year))].sort((a,b)=>a-b);
  const FORK_X=Object.fromEntries(years.map((year,i)=>[year,70+600*i/Math.max(1,years.length-1)]));
  const at=place(tree,FORK_X);
  const pending=solved.kind==='native_pending_plan';
  const native = pending || Object.values(solved.out).some(o => o?.evidence?.kind === 'native_opening_trajectories');
  const [tip,setTip] = useState(null);
  const show = (ev, id) => setTip({id, style: tipPlace(ev.currentTarget.getBoundingClientRect())});
  const open = node => node.leaves.filter(l => !removed.has(l.leaf));
  const worst = node => open(node).reduce((top, l) => Math.max(top, solved.out[l.leaf]?.ess ?? -1), -1);
  const colour = node => { const w = worst(node); return w < 0 ? 'off' : band(w); };
  const toggle = node => { const ids = node.leaves.map(l => l.leaf); onToggle(ids, ids.every(id => removed.has(id))); };
  const key = (ev, node) => { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); toggle(node); } };
  const schedule = l => { const steps = []; for (let f = l.parent; f; f = f.parent) if (solved.forks[f.fork]) steps.unshift(shareText(solved.forks[f.fork].share)); return steps.join(' → '); };
  const height = HEAD + ROW * tree.leaves.length + 10;
  const branches = [];
  (function walk(node) {
    if (node.leaf) return;
    for (const [label, child] of node.kids) {
      const a = at.get(node), b = at.get(child), dy = b.y - a.y, r = Math.min(10, Math.abs(dy)), s = Math.sign(dy);
      branches.push({node: child, label, kind: colour(child), on: open(child).length,
        d: `M${a.x} ${a.y} L${a.x} ${b.y - s * r} Q${a.x} ${b.y} ${a.x + r} ${b.y} L${b.x} ${b.y}`, lx: a.x + 16, ly: b.y - 8});
      walk(child);
    }
  })(tree.root);
  const order = {off: 0, good: 1, warning: 2, serious: 3, critical: 4};
  branches.sort((a, b) => order[a.kind] - order[b.kind]);
  const stroke = kind => kind === 'off' ? 'var(--fork-off)' : `var(--fork-${kind})`;
  const rootAt = at.get(tree.root), rootKind = colour(tree.root);
  return <section className="fork-card" aria-label="Forking timeline">
    <div className="fork-inner">
      <svg className="fork-tree" width={WIDTH} height={height} viewBox={`0 0 ${WIDTH} ${height}`} role="group" aria-label="Declared decision timeline">
        <text x="14" y="16" className="fork-date">TODAY</text>
        {Object.entries(FORK_X).map(([year, x]) => <Fragment key={year}>
          <line x1={x} x2={x} y1={HEAD - 6} y2={height - 6} className="fork-guide"/>
          <text x={x - 4} y="16" className="fork-date">{`JAN ${year}`}</text>
          <text x={x - 4} y="33" className="fork-question">{Object.values(tree.forks).find(n=>n.year===Number(year))?.question}</text>
        </Fragment>)}
        <path d={`M14 ${rootAt.y} L${rootAt.x} ${rootAt.y}`} className={`fork-edge${rootKind === 'off' ? ' off' : ''}`} stroke={stroke(rootKind)}/>
        {branches.map(({node, label, kind, on, d, lx, ly}) => <g key={node.fork || node.leaf} className={`fork-branch${kind === 'off' ? ' off' : ''}`} tabIndex={0} role="checkbox" aria-checked={on > 0}
          aria-label={`${node.trail}: ${on} of ${node.leaves.length} paths selected`} onClick={() => toggle(node)} onKeyDown={ev => key(ev, node)}>
          <title>{on ? 'Click to unselect this branch and everything beyond it' : 'Click to select this branch again'}</title>
          <path d={d} className={`fork-edge${kind === 'off' ? ' off' : ''}`} stroke={stroke(kind)}/>
          {node.fork && <text x={lx} y={ly} className="fork-edge-label">{label}</text>}
          <path d={d} className="fork-hit"/>
        </g>)}
        {Object.values(tree.forks).map(node => {
          const choice = solved.forks[node.fork], {x, y} = at.get(node);
          const text = choice ? `${choice.changed ? (choice.share < choice.previous ? '↓' : '↑') : ''}${shareText(choice.share)}` : '—';
          const w = Math.round(text.length * 6.8 + 16);
          return <g key={node.fork} className={`fork-node${choice?.changed ? ' changed' : ''}${choice ? '' : ' dead'}`}>
            <title>{choice ? `${choice.changed ? 'Change to' : 'Keep'} ${shareText(choice.share)} stocks until ${node.when}` : pending && open(node).length ? 'Allocation not yet evaluated' : 'No paths selected beyond this fork'}</title>
            <rect x={x + 13} y={y - 9} width={w} height="18" rx="9" className="fork-pill"/>
            <text x={x + 13 + w / 2} y={y + 4} textAnchor="middle" className="fork-pill-text">{text}</text>
            <circle cx={x} cy={y} r="6"/>
          </g>;
        })}
      </svg>
      <div className="fork-ledger">
        <div className="fork-ledger-head"><span/><span>PATH ENDS</span><span>ESSENTIALS AT RISK</span><span>{native ? 'CASH GOALS FUNDED' : 'GOALS FUNDED'}</span></div>
        {tree.leaves.map(l => {
          const o = solved.out[l.leaf];
          return <div key={l.leaf} className={`fork-leaf${o ? '' : ' gone'}`}>
            <button type="button" aria-pressed={!!o} onClick={() => toggle(l)} aria-describedby={tip?.id === l.leaf ? 'fork-tip' : undefined}
              onMouseEnter={ev => show(ev, l.leaf)} onMouseLeave={() => setTip(null)} onFocus={ev => show(ev, l.leaf)} onBlur={() => setTip(null)}
              aria-label={o ? `${describe(l.leaf,plan)}: essentials at risk ${pct(o.ess)}, ${native ? 'cash goals funded' : 'goals funded'} ${pct(o.goal, 0)}` : `${describe(l.leaf,plan)}: not selected`}>
              <Glyph kind={o ? band(o.ess) : 'off'}/>
              <span className="name">{l.label}</span>
              <span className="num">{o ? pct(o.ess) : '—'}</span>
              <span className="num soft">{o ? pct(o.goal, 0) : '—'}</span>
            </button>
          </div>;
        })}
      </div>
    </div>
    {tip && <PathTip plan={plan} id={tip.id} outcome={solved.out[tip.id]} shares={schedule(tree.leaves.find(l => l.leaf === tip.id))} pending={pending} style={tip.style}/>}
  </section>;
}
