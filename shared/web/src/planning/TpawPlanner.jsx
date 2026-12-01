import {useEffect, useMemo, useState} from 'react';
import SpendingDetails from './SpendingDetails.jsx';
import NativeCheck from './NativeCheck.jsx';
import {flattenGoals, spendingSummary, receiptMatches} from './spending-model.js';
import './simple.css';
import './tpaw.css';

async function get(url, options) {
  const response = await fetch(url, options);
  const data = await response.json();
  if (!response.ok) throw new Error(data.error || 'Could not load planning data.');
  return data;
}
/**
 * Check: what the tightest selected path leaves room for, on Plan's stock
 * shares. `life` is that path, `chain` its shared stretches from Plan, `share`
 * the stock share Plan recommends today, and `count` how many paths are selected.
 */
const chainKey = chain => JSON.stringify((chain || []).map(s => [s.life,s.until_year,s.held_stock]));

export default function TpawPlanner({life, chain, count = 1, contextId, recommendationId, cache: sharedCache}) {
  const [ownCache]=useState(()=>({previews:new Map(),spending:new Map()}));
  const cache=sharedCache || ownCache;
  const [response,setResponse] = useState(null);
  const [retry,setRetry] = useState(0);
  const [computeRequest,setComputeRequest] = useState(null);
  const spendKey=contextId || 'session';
  const [spendResponse,setSpendResponse] = useState(null);
  const spending=spendResponse?.key===spendKey ? spendResponse.value : cache.spending.get(spendKey)?.value || null;
  const setSpending=value=>setSpendResponse({key:spendKey,value});
  const [spendFailure,setSpendFailure] = useState(null);
  const spendError = spendFailure?.retry===retry && spendFailure.key===spendKey ? spendFailure.message : '';
  const selected = useMemo(() => life ? [life] : [], [life]);
  const cacheKey=JSON.stringify([contextId,recommendationId,selected,chainKey(chain)]);
  const requestKey=JSON.stringify([cacheKey,retry]);
  const cached=retry===0?cache.previews.get(cacheKey)?.value:null;
  const activeResponse = response?.key===requestKey ? response : cached?{value:cached}:null;
  const loading = !activeResponse;
  const error = activeResponse?.error || '';
  useEffect(() => {
    if (!selected.length || !contextId || !recommendationId) return;
    let cancelled=false;
    const timer=setTimeout(()=>{
      if(retry) cache.previews.delete(cacheKey);
      let entry=cache.previews.get(cacheKey);
      if(!entry){
        entry={};
        entry.promise=get('/api/planning/preview',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({... (chain?{selected,chain}:{selected}),...(contextId?{context_id:contextId}:{}),recommendation_id:recommendationId,...(computeRequest===requestKey?{compute:true}:{})})})
          .then(value=>{
            if(!receiptMatches(value,selected) || (value.recommendation_id ?? null)!==recommendationId || value.kind!=='conditional_check' || (contextId && (value.context_id!==contextId || chainKey(value.chain)!==chainKey(chain)))) throw new Error('The result does not match this life plan. Please retry.');
            entry.value=value;return value;
          }).catch(error=>{cache.previews.delete(cacheKey);throw error;});
        cache.previews.set(cacheKey,entry);
      }
      entry.promise.then(value=>{if(!cancelled)setResponse({key:requestKey,value});},e=>{if(!cancelled)setResponse({key:requestKey,error:e.message});});
    },250);
    return()=>{clearTimeout(timer);cancelled=true;};
  },[cacheKey,requestKey,computeRequest,cache.previews,chain,contextId,recommendationId,retry,selected]);
  useEffect(()=>{
    let cancelled=false;
    const key=spendKey;
    if(retry || (cache.spending.get(key)?.loadedAt && Date.now()-cache.spending.get(key).loadedAt>300000)) cache.spending.delete(key);
    let entry=cache.spending.get(key);
    if(!entry){
      entry={};
      entry.promise=Promise.all([get('/api/planning/spending'),get('/api/planning/mapping'),get('/api/planning/goals')])
        .then(([obs,mapping,plan])=>{entry.loadedAt=Date.now();entry.value={obs,mapping,goals:flattenGoals(plan.ladder)};return entry.value;})
        .catch(e=>{cache.spending.delete(key);throw e;});
      cache.spending.set(key,entry);
    }
    entry.promise.then(()=>{if(!cancelled)setSpendResponse({key,value:entry.value});},e=>{if(!cancelled)setSpendFailure({key,retry,message:e.message});});
    return()=>{cancelled=true;};
  },[spendKey,retry,cache.spending]);
  const current = receiptMatches(activeResponse?.value,selected) ? activeResponse.value : null;
  const summary = spending ? spendingSummary(spending.obs, spending.mapping, spending.goals) : null;
  const fx = current?.cad_usd || spending?.obs.cad_usd || 1;
  if (!life) return <section className="simple-intro"><h1>Room for <em>the life you want.</em></h1><p>No paths are selected. Select at least one in Plan.</p></section>;
  return <>
    {current ? <NativeCheck result={current} summary={summary}/> : <>
      <section className="simple-intro"><h1>Room for <em>the life you want.</em></h1>
        <p>{count > 1 ? `The tightest of your ${count} selected paths` : 'Your selected path'}, on the stock shares from Plan.</p>
      </section>
      {loading && <p role="status">{recommendationId ? 'Comparing spending trajectories…' : 'Recommendation pending'}</p>}
    </>}
    {error && <p className="load-error" role="alert">{error} <button onClick={() => {
      setComputeRequest(JSON.stringify([cacheKey,retry+1]));setRetry(x=>x+1);
    }}>Calculate Check</button></p>}
    {spendError && <p className="load-error" role="alert">{spendError} <button onClick={() => setRetry(x=>x+1)}>Retry</button></p>}
    {spending && <SpendingDetails {...spending} fx={fx} onSaved={mapping => {const value={...spending,mapping};const entry=cache.spending.get(spendKey);if(entry)entry.value=value;setSpending(value);}}/>}
  </>;
}
