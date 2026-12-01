// @vitest-environment jsdom
import {afterEach,expect,it} from 'vitest';
import {cleanup,fireEvent,render,screen} from '@testing-library/react';
import OutcomeDistribution from './OutcomeDistribution.jsx';
afterEach(cleanup);
const data=(count,mean) => ({expected:mean,histogram:{min:0,max:2,samples:1000,bins:[{low:0,high:1,count},{low:1,high:2,count:1000-count}]}});
it('compares likelihood shading on a shared scale and expected markers, one life at a time', () => {
  render(<OutcomeDistribution pairs={[{id:'a',label:'One child',planned:data(100,1.4),allowance:data(400,1.1)},{id:'b',label:'Three children',planned:data(800,.7),allowance:data(900,.6)}]} format={String} unit="trips/yr" title="Travel"/>);
  expect(document.querySelectorAll('.distribution-track')).toHaveLength(2);
  const bands=[...document.querySelectorAll('.distribution-band')];
  expect(Number(bands[0].style.getPropertyValue('--likelihood'))).toBeLessThan(Number(bands[2].style.getPropertyValue('--likelihood')));
  expect(Number(bands[1].style.getPropertyValue('--likelihood'))).toBe(1);
  expect(bands[2].getAttribute('aria-label')).toContain('40% of futures');
  const markers=document.querySelectorAll('.distribution-expected');
  expect(markers[0].style.left).toBe('70%'); expect(parseFloat(markers[1].style.left)).toBeCloseTo(55);
  fireEvent.change(screen.getByRole('combobox'),{target:{value:'b'}});
  expect(document.querySelector('.distribution-band').getAttribute('aria-label')).toContain('80% of futures');
  expect(markers[0].style.left).toBe('35%');
  expect(document.querySelector('p')).toBeNull();
});
it('shows certain full funding as an endpoint instead of manufacturing a shortfall range', () => {
  const value={expected:77,histogram:{min:0,max:77,samples:1000,bins:[{low:77,high:77,count:1000}]}};
  render(<OutcomeDistribution pairs={[{id:'a',label:'Plan',planned:value,allowance:value}]} format={String} unit="years" title="Essentials"/>);
  const bands=[...document.querySelectorAll('.distribution-band')];
  expect(bands).toHaveLength(2);
  expect(bands.every(b=>b.classList.contains('point-outcome') && b.style.left==='100%')).toBe(true);
  expect(bands[0].getAttribute('aria-label')).toContain('100% of futures');
  expect([...document.querySelectorAll('.distribution-expected')].every(p=>p.style.left==='100%')).toBe(true);
});
