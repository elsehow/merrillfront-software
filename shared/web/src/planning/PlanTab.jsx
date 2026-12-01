import ForkTimeline from './ForkTimeline.jsx';
import {recommendation} from './fork-model.js';

const shareText = v => `${Math.round(v)}%`;

/** Plan: the stock share to hold now, and the forking timeline behind it. */
export default function PlanTab({plan, tree, solved, published=false, pending=false, removed, onToggle, onReset}) {
  const rec = recommendation(solved,tree), total = tree.leaves.length;
  return <>
    <section className="simple-answer fork-stat" aria-label={pending ? 'Allocation recommendation pending' : 'Recommended allocation to stocks'}>
      <div className="simple-answer-context"><span>{pending ? 'RECOMMENDATION PENDING' : 'RECOMMENDED ALLOCATION TO STOCKS'}</span><span>{total - removed.size} of {total} paths selected</span></div>
      {pending ? <div className="simple-number">—<span className="number-unit">stocks</span></div> : rec ? <>
        <div className="simple-number">{shareText(rec.share)}<span className="number-unit">stocks</span></div>
        <p className="fork-stat-lead">{published && 'Shared with Optimize and Check.'}</p>
        {rec.changes.length > 0 && <ul className="fork-stat-changes">{rec.changes.map(c =>
          <li key={c.fork}>From {`January ${c.from}`}: <strong>{shareText(c.share)}</strong> on the branch “{c.trail}”.</li>)}</ul>}
      </> : <p className="fork-stat-lead">No paths are selected. Click a path below to select it again.</p>}
      <p className="simple-answer-note"><span>{!pending && 'Hold the share shown on each fork until that fork. '}Click a branch or a path to unselect it.</span>
        {removed.size > 0 && <button type="button" onClick={onReset}>Select all paths</button>}</p>
    </section>
    <ForkTimeline plan={plan} tree={tree} solved={solved} removed={removed} onToggle={onToggle}/>
  </>;
}
