import {useCallback,useEffect,useRef,useState} from 'react';
import TradeRecommendation from './TradeRecommendation.jsx';

const phases=new Set(['idle','queued','preparing','running','published','unsupported','failed','interrupted']);
const labels={queued:'Queued',preparing:'Preparing trades and checking the model',running:'Evaluating household plans',
  published:'Recommendation ready',unsupported:'Model validation required',failed:'Calculation failed',interrupted:'Calculation needs inspection'};
async function request(options) {
  const response=await fetch('/api/planning/native-search',options);
  const value=await response.json();
  if(!response.ok)throw new Error(value.error || 'The native search is unavailable.');
  if(value.kind!=='native_recommendation_job_status' || value.schema_version!==1 || !phases.has(value.phase) ||
    typeof value.active!=='boolean' || value.recommendation_eligible!==false || value.execution_authority!==false ||
    (value.phase!=='idle' && (!value.job_id || !value.context_id || !value.selection_id)))
    throw new Error('The calculation returned an invalid status.');
  return value;
}

/** Status polling is read-only; only an explicit button click starts work. */
export default function NativeSearch({contextId,selectionId,selected=[],recommendationId,allocationId}) {
  const [value,setValue]=useState(null),[error,setError]=useState(''),[launching,setLaunching]=useState(false);
  const live=useRef(false),sequence=useRef(0),announced=useRef(null),pending=useRef(false);
  const connected=!!contextId && !!selectionId;
  const load=useCallback(()=>{
    if(!connected || pending.current)return;
    const generation=++sequence.current;
    return request().then(next=>{
      if(live.current && generation===sequence.current){setValue(next);setError('');}
    }).catch(e=>{if(live.current && generation===sequence.current)setError(e.message);});
  },[connected]);
  useEffect(()=>{
    const counter=sequence;
    live.current=true;load();window.addEventListener('focus',load);
    return()=>{live.current=false;counter.current++;window.removeEventListener('focus',load);};
  },[load]);
  useEffect(()=>{
    if(!value?.active)return;
    const timer=setInterval(load,2500);return()=>clearInterval(timer);
  },[value?.active,load]);
  const matches=value?.context_id===contextId && value?.selection_id===selectionId;
  useEffect(()=>{
    if(matches && value?.phase==='published' && value.publication_id && announced.current!==value.publication_id){
      announced.current=value.publication_id;
      window.dispatchEvent(new Event('merrillfront:recommendation'));
    }
  },[matches,value]);
  async function start() {
    if(!connected || !selected.length || pending.current || value?.active || value?.phase==='interrupted')return;
    const generation=++sequence.current;
    pending.current=true;
    setLaunching(true);setError('');
    try {
      const next=await request({method:'POST',headers:{'Content-Type':'application/json'},
        body:JSON.stringify({context_id:contextId,selection_id:selectionId})});
      if(live.current && generation===sequence.current)setValue(next);
    } catch(e) {if(live.current && generation===sequence.current)setError(e.message);}
    finally{pending.current=false;if(live.current)setLaunching(false);}
  }
  // A historical worker completion is not current recommendation authority.
  // Only the shared receipt can make a publication ready in this view.
  const relevant=(matches && (value?.phase!=='published' || value.publication_id===recommendationId))
    || value?.active || value?.phase==='interrupted';
  return <>
    <section className="trade-recommendation" aria-label="Native household calculation">
      {!recommendationId && <div className="trade-heading"><h2>Household recommendation</h2>
        <button onClick={start} disabled={!connected || !selected.length || launching || value?.active || value?.phase==='interrupted'}>
          {launching || value?.active ? 'Evaluating…' : 'Find household recommendation'}
        </button></div>}
      {relevant && value.phase!=='idle' && <p role="status">{!matches && value.active ? 'Previous calculation · ' : ''}{labels[value.phase]}</p>}
      {(error || (relevant && value.error)) && <p role="alert">{error || value.error}</p>}
      {relevant && value.blockers?.length>0 && <ul role="alert">{value.blockers.map(text=><li key={text}>{text}</li>)}</ul>}
    </section>
    <TradeRecommendation allocationId={allocationId} allocationRequired recommendationId={recommendationId} onRefresh={start}/>
  </>;
}
