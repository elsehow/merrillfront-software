import {useCallback, useEffect, useMemo, useState} from 'react';
import PlanTab from './PlanTab.jsx';
import TpawPlanner from './TpawPlanner.jsx';
import AllocationTab from './AllocationTab.jsx';
import {useLiveAllocation} from './useLiveAllocation.js';
import {buildTree, pendingPlan, planMatches, publishedPolicy, selectedLives} from './fork-model.js';
import './simple.css';
import './tpaw.css';
import './forks.css';

const KEY = 'merrillfront:plan-paths:v1';
const tabOf = path => ['check','optimize'].find(t => path.replace(/\/+$/, '').endsWith(`/${t}`)) ?? 'plan';
function savedPaths() {
  try {
    const ids = JSON.parse(localStorage.getItem(KEY));
    return new Set(Array.isArray(ids) ? ids.filter(id => typeof id==='string') : []);
  } catch { return new Set(); /* Storage is optional. */ }
}

/**
 * Three views of one native recommendation and one selection of life paths.
 */
export default function PlanningApp() {
  const [checkCache] = useState(()=>({previews:new Map(),spending:new Map()}));
  const [tab,setTab] = useState(() => tabOf(window.location.pathname));
  const [removed,setRemoved] = useState(savedPaths);
  const [plan,setPlan] = useState(null);
  const [runtime,setRuntime] = useState(null);
  useEffect(()=>{let active=true;fetch('/api/runtime-info').then(r=>r.ok?r.json():null).then(v=>{if(active)setRuntime(v);}).catch(()=>{});return()=>{active=false;};},[]);
  const [failure,setFailure] = useState(null);
  const [retry,setRetry] = useState(0);
  useEffect(() => {
    const back = () => setTab(tabOf(window.location.pathname));
    window.addEventListener('popstate', back);
    return () => window.removeEventListener('popstate', back);
  }, []);
  useEffect(() => { try {localStorage.setItem(KEY, JSON.stringify([...removed]));} catch { /* Storage is optional. */ } }, [removed]);
  useEffect(() => {
    let cancelled = false;
    fetch('/api/planning/forks').then(async response => {
      const data = await response.json();
      if (!response.ok) throw new Error(data.error || 'Could not load the plan.');
      if (!planMatches(data)) throw new Error('The plan does not match this view. Please retry.');
      if (!cancelled) {
        setPlan(data);
        setRemoved(previous=>new Set(data.saved_selection
          ? Object.keys(data.lives).filter(id=>!data.saved_selection.selected.includes(id))
          : [...previous].filter(id=>data.lives[id])));
      }
    }).catch(e => {if (!cancelled) setFailure({retry, message:e.message});});
    return () => {cancelled = true;};
  }, [retry]);
  const error = !plan && failure?.retry === retry ? failure.message : '';
  const provisional = useMemo(() => plan ? pendingPlan(plan,removed) : null, [plan, removed]);
  const paths = useMemo(() => plan ? selectedLives(plan, removed) : [], [plan, removed]);
  const allocationTarget=useLiveAllocation(plan,paths);
  const published=plan ? publishedPolicy(plan,paths,allocationTarget) : null;
  const solved=published?.solved || provisional;
  const life = paths[0];   // Check always shows the tightest selected path.
  const chain = published?.policy?.chains[life] ?? null;
  const toggle = useCallback((ids, select) => setRemoved(previous => {
    const next = new Set(previous);
    for (const id of ids) { if (select) next.delete(id); else next.add(id); }
    return next;
  }), []);
  const checkContext=useCallback(()=>{
    if(!plan?.context_id)return;
    fetch('/api/planning/context').then(async r=>{const v=await r.json();if(!r.ok)throw new Error(v.error || 'Could not verify planning inputs.');return v;})
      .then(v=>{if(v.context_id!==plan.context_id){checkCache.previews.clear();checkCache.spending.clear();setPlan(null);setRetry(n=>n+1);}})
      .catch(e=>{setPlan(null);setFailure({retry,message:e.message});});
  },[plan,retry,checkCache]);
  useEffect(()=>{window.addEventListener('focus',checkContext);return()=>window.removeEventListener('focus',checkContext);},[checkContext]);
  const go = (event, next) => {
    event.preventDefault();
    checkContext();
    if (next !== tab) window.history.pushState(null, '', `/${next}`);
    setTab(next);
  };
  return <div className="family-study tpaw-planner">
    <header className="simple-header"><a className="simple-brand" href="/">merrill<span>front</span></a>
      <nav className="planner-tabs" aria-label="Views">
        {[['plan','Plan'],['check','Check'],['optimize','Optimize']].map(([id,label]) => <a key={id} href={`/${id}`} aria-current={tab === id ? 'page' : undefined} onClick={e => go(e,id)}>{label}</a>)}
      </nav>
      <span className="simple-study"><i/>{runtime?.synthetic_data ? 'DEMO · INVENTED MARKET DATA' : 'LIFE FIRST · REAL CAD'}</span></header>
    <main className={`simple-main${tab === 'plan' ? ' plan-main' : ''}`}>
      {published?.error ? <p role="alert" className="load-error">{published.error}</p>
        : tab === 'optimize' ? <AllocationTab share={solved?.forks.root?.share} portfolio={plan?.portfolio} plan={plan} target={allocationTarget} onRefreshPlan={()=>{setPlan(null);setRetry(x=>x+1);}}/> : !plan ? (error
          ? <p className="load-error" role="alert">{error} <button onClick={() => setRetry(x => x+1)}>Retry</button></p>
          : <p className="fork-loading" role="status">Loading the plan…</p>)
        : tab === 'plan'
          ? <PlanTab plan={plan} tree={buildTree(plan)} solved={solved} published={!!published} pending={!published} removed={removed} onToggle={toggle} onReset={() => setRemoved(new Set())}/>
          : allocationTarget.pending ? <p role="status">Connecting the shared allocation…</p>
          : !published ? <p role="status">Recommendation pending · <a href="/optimize" onClick={e=>go(e,'optimize')}>Optimize</a></p>
          : <TpawPlanner life={life} chain={chain} share={solved.forks.root?.share} count={paths.length} contextId={plan.context_id} recommendationId={published ? allocationTarget.recommendation_id : null} cache={checkCache}/>}
    </main>
  </div>;
}
