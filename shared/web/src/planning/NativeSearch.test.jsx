// @vitest-environment jsdom
import {afterEach,expect,it,vi} from 'vitest';
import {cleanup,fireEvent,render,screen,waitFor} from '@testing-library/react';
import NativeSearch from './NativeSearch.jsx';

const job={kind:'native_recommendation_job_status',schema_version:1,job_id:'job',
  context_id:'context',selection_id:'selection',recommendation_eligible:false,execution_authority:false};
const props={contextId:'context',selectionId:'selection',selected:['life']};
const reply=value=>Promise.resolve({ok:true,json:async()=>value});
afterEach(()=>{cleanup();vi.unstubAllGlobals();});

it('keeps an interrupted job stopped across focus and repeated clicks',async()=>{
  const fetcher=vi.fn(()=>reply({...job,phase:'interrupted',active:false,error:'Inspect the retained attempt.'}));
  vi.stubGlobal('fetch',fetcher);render(<NativeSearch {...props}/>);
  await screen.findByText('Calculation needs inspection');
  const button=screen.getByRole('button',{name:'Find household recommendation'});
  expect(button.disabled).toBe(true);
  fireEvent.click(button);fireEvent.focus(window);
  await waitFor(()=>expect(fetcher).toHaveBeenCalledTimes(2));
  expect(fetcher.mock.calls.every(([,options])=>!options?.method)).toBe(true);
});

it('never adopts another selection’s publication',async()=>{
  const adopted=vi.fn();window.addEventListener('merrillfront:recommendation',adopted);
  try {
    const fetcher=vi.fn(()=>reply({...job,selection_id:'old',phase:'published',active:false,publication_id:'old-publication'}));
    vi.stubGlobal('fetch',fetcher);render(<NativeSearch {...props}/>);
    fireEvent.focus(window);
    await waitFor(()=>expect(fetcher).toHaveBeenCalledTimes(2));
    expect(adopted).not.toHaveBeenCalled();
    expect(screen.queryByText('Recommendation ready')).toBeNull();
  } finally {window.removeEventListener('merrillfront:recommendation',adopted);}
});

it('does not let a status refresh overwrite an in-flight explicit launch',async()=>{
  let finish;
  const fetcher=vi.fn((url,options)=>options?.method==='POST'
    ? new Promise(resolve=>{finish=()=>resolve({ok:true,json:async()=>({...job,phase:'running',active:true})});})
    : reply({...job,phase:'idle',active:false}));
  vi.stubGlobal('fetch',fetcher);render(<NativeSearch {...props}/>);
  await waitFor(()=>expect(fetcher).toHaveBeenCalledTimes(1));
  const button=screen.getByRole('button',{name:'Find household recommendation'});
  fireEvent.click(button);fireEvent.click(button);fireEvent.focus(window);
  expect(fetcher).toHaveBeenCalledTimes(2);
  finish();
  await screen.findByText('Evaluating household plans');
  expect(screen.getByRole('button',{name:'Evaluating…'}).disabled).toBe(true);
});


it('a completed job cannot keep a revoked recommendation ready',async()=>{
  const fetcher=vi.fn(()=>reply({...job,phase:'published',active:false,publication_id:'publication'}));
  vi.stubGlobal('fetch',fetcher);
  const view=render(<NativeSearch {...props} recommendationId="publication"/>);
  await screen.findByText('Recommendation ready');
  // Household authority has been revoked while the immutable worker status
  // still correctly records its historical publication.
  view.rerender(<NativeSearch {...props}/>);
  expect(screen.queryByText('Recommendation ready')).toBeNull();
  expect(screen.getByRole('button',{name:'Find household recommendation'})).toBeTruthy();
  expect(fetcher.mock.calls.every(([,options])=>!options?.method)).toBe(true);
});
