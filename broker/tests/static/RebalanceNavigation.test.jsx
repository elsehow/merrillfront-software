import { render, screen, cleanup, fireEvent } from '@testing-library/preact';
import { afterEach, expect, test, vi } from 'vitest';

vi.mock('@tanstack/react-query', () => ({useIsMutating: () => 0}));
vi.mock('../../src/queries/useConfig.js', () => ({useConfig: () => ({data: {default_allocation: 'equity96'}})}));
vi.mock('../../src/queries/usePortfolio.js', () => ({usePortfolio: () => ({data: {total_value: 1000}})}));
vi.mock('../../src/lib/url.js', () => ({useAsOf: () => null}));
const calls = vi.hoisted(()=>({rebalance:[],chart:[]}));
vi.mock('../../src/queries/useRebalance.js', () => ({useRebalance: (target, options) => { calls.rebalance.push(options); return ({
  rows: [], tax: {warnings: ['Assumption to review']}, isFetching: false,
  optimizer: {solver_status: 'optimal', harvest_sells: [], cash_buys: [],
    review: {plan_id: 'stable', export_blockers: [], review_instructions: [], warnings: []}},
}); }}));
vi.mock('../../src/components/HouseholdComparison.jsx', () => ({HouseholdComparison: props => {calls.chart.push(props); return <div role="img" aria-label="Household goals"/>;}}));
vi.mock('../../src/components/AllocationTable.jsx', () => ({AllocationTable: () => null}));
import { RebalanceView } from '../../src/components/rebalance/RebalanceView.jsx';

afterEach(() => {cleanup(); vi.restoreAllMocks();});

test('details navigation moves assumptions out of the trading flow and back', () => {
  vi.spyOn(window, 'scrollTo').mockImplementation(() => {});
  render(<RebalanceView />);
  expect(screen.queryByText('Assumption to review')).toBeNull();
  fireEvent.click(screen.getByRole('button', {name: /Assumptions & details/}));
  expect(screen.getByRole('heading', {name: 'Plan details'})).toBeTruthy();
  expect(screen.getByText('Assumption to review')).toBeTruthy();
  expect(screen.getByRole('button', {name: 'Plan details'}).getAttribute('aria-pressed')).toBe('true');
  fireEvent.click(screen.getByRole('button', {name: 'Rebalance', exact: true}));
  expect(screen.queryByRole('heading', {name: 'Plan details'})).toBeNull();
  expect(screen.queryByText('Assumption to review')).toBeNull();
});


test('the reviewed rebalance can be downloaded without a household study', () => {
  vi.spyOn(window, 'scrollTo').mockImplementation(() => {});
  render(<RebalanceView/>);
  expect(screen.queryByRole('group',{name:'Simplification preference'})).toBeNull();
  expect(calls.rebalance.at(-1)).toEqual({asOf:null});
  expect(calls.chart).toHaveLength(0);
  fireEvent.click(screen.getByRole('button',{name:'Plan details',exact:true}));
  const href=screen.getByRole('link',{name:'Download plan + lots'}).getAttribute('href');
  expect(href).toContain('plan_id=stable');
  expect(href).not.toContain('simplification');
});
