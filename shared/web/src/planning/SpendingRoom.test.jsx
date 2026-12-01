// @vitest-environment jsdom
import {afterEach, expect, it} from 'vitest';
import {cleanup, render, screen} from '@testing-library/react';
import SpendingRoom from './SpendingRoom.jsx';

afterEach(cleanup);
const summary = {recurringMonthlyUsd:5000, essentialMonthlyUsd:2000, discretionaryMonthlyUsd:3000, unmodeledMonthlyUsd:0};

it('distinguishes additional room from the total allowance', () => {
  render(<SpendingRoom summary={summary} budgetCad={6500} fx={1}/>);
  expect(screen.getByText('+$1,500')).toBeTruthy();
  expect(screen.getByText('Estimated total allowance')).toBeTruthy();
  expect(screen.getByText('$6,500')).toBeTruthy();
  expect(screen.getByRole('img').getAttribute('aria-label')).toContain('Current spending $5,000; estimated total allowance $6,500; additional room $1,500');
  expect(screen.getByText('You are here')).toBeTruthy();
});

it('shows an overrun as spending above the allowance, with no additional-room segment', () => {
  render(<SpendingRoom summary={summary} budgetCad={4000} fx={1}/>);
  expect(screen.getByText('Spending above the estimate')).toBeTruthy();
  expect(screen.getByRole('img').getAttribute('aria-label')).toContain('above the estimate by $1,000');
  expect(document.querySelector('.spending-available')).toBeNull();
  expect(document.querySelector('.spending-excess')).toBeTruthy();
});

it('shows zero room at the allowance, without suggesting an overrun', () => {
  render(<SpendingRoom summary={summary} budgetCad={5000} fx={1}/>);
  expect(screen.getByText('+$0')).toBeTruthy();
  expect(screen.queryByText('Spending above the estimate')).toBeNull();
});

it('keeps unclassified spending visible and withholds the scale until a current plan is available', () => {
  render(<SpendingRoom summary={{...summary,recurringMonthlyUsd:5500,unmodeledMonthlyUsd:500}} budgetCad={null} fx={1} pending="Loading plan…"/>);
  expect(screen.getByText('Unclassified')).toBeTruthy();
  expect(screen.getByText('$5,500')).toBeTruthy();
  expect(screen.getByText('Loading plan…')).toBeTruthy();
  expect(screen.queryByRole('img')).toBeNull();
});
