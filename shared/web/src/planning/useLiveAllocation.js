import {useEffect,useRef,useState} from 'react';

// Runs at app scope, including while Plan or Check is open. A changed selection
// must revoke the old broker target even before the user visits Optimize.
export function useLiveAllocation(plan,selected) {
  const [result,setResult]=useState(null);
  const initializedPlan=useRef(null);
  const key=JSON.stringify([plan?.context_id,[...selected].sort()]);
  useEffect(()=>{
    let live=true,sequence=0;
    const [contextId,selection]=JSON.parse(key);
    if(!contextId)return;
    // Browser startup and refresh are reads. Only a deliberate life-selection
    // change (or initial selection of a new context) writes shared state.
    const saved=plan.saved_selection;
    const restore=initializedPlan.current!==plan && saved?.context_id===contextId
      && JSON.stringify([...saved.selected].sort())===JSON.stringify(selection);
    initializedPlan.current=plan;
    const load=(write=false)=>{
      const current=++sequence;
      fetch('/api/planning/allocation-target',write ? {method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify({context_id:contextId,selected:selection,selection_version:Date.now()})} : {method:'GET'})
      .then(async r=>{const value=await r.json();if(!r.ok)throw new Error(value.error || 'Could not connect the Plan allocation.');return value;})
      .then(value=>{if(live && current===sequence)setResult({key,value});})
      .catch(e=>{if(live && current===sequence)setResult({key,value:{reason:e.message}});});
    };
    load(!restore);
    const refresh=()=>load();
    window.addEventListener('focus',refresh);
    window.addEventListener('merrillfront:recommendation',refresh);
    return()=>{live=false;window.removeEventListener('focus',refresh);window.removeEventListener('merrillfront:recommendation',refresh);};
  },[key,plan]);
  if(!plan?.context_id)return {reason:'Refresh Plan to connect current household holdings.'};
  return result?.key===key?result.value:{reason:'Connecting Plan’s allocation…',pending:true};
}
