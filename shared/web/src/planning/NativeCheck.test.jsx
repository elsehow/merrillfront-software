// @vitest-environment jsdom
import {afterEach, expect, it} from 'vitest';
import {cleanup, render, screen} from '@testing-library/react';
import NativeCheck from './NativeCheck.jsx';
import {receiptMatches} from './spending-model.js';

import {nativeReceipt} from './nativeCheckFixture.js';
afterEach(cleanup);

it('shows native opening observations and survivor-conditioned spending without the old tax approximation',()=>{
  render(<NativeCheck result={nativeReceipt()} summary={{recurringMonthlyUsd:150}}/>);
  expect(screen.getByText('$200/mo')).toBeTruthy();
  expect(screen.getAllByText('$100')).toHaveLength(2);
  expect(screen.getByText('Per month, among futures still alive at that month.')).toBeTruthy();
  expect(screen.getAllByText('80.0%')).toHaveLength(2);
  expect(screen.queryByText(/0.5% annual portfolio drag/)).toBeNull();
  expect(document.querySelector('svg').innerHTML).not.toMatch(/NaN|Infinity/);
});

it('does not turn missing or unfunded observations into available room',()=>{
  const receipt=nativeReceipt();
  const data=receipt.alternatives[1].cases[0];
  data.opening={observed_paths:1,funded_paths:0,extra_after_scheduled_usd:null};
  data.essential_shortfall_paths=1;
  render(<NativeCheck result={receipt}/>);
  expect(screen.getByText('—')).toBeTruthy();
  expect(screen.getByText('1 opening budgets unavailable')).toBeTruthy();
  expect(screen.getByText('Full allowance: 1/2 futures with any essential shortfall')).toBeTruthy();
});

it('only accepts complete native selections with matching alternatives',()=>{
  const receipt=nativeReceipt();
  expect(receiptMatches(receipt,['a'])).toBe(true);
  expect(receiptMatches(receipt,['b'])).toBe(false);
  expect(receiptMatches({...receipt,execution_authority:true},['a'])).toBe(false);
  receipt.alternatives[1].cases=[];
  expect(receiptMatches(receipt,['a'])).toBe(false);
});
