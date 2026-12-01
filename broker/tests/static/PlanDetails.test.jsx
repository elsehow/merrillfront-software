import { render, screen, cleanup, fireEvent } from '@testing-library/preact';
import { afterEach, expect, test, vi } from 'vitest';
import { PlanDetails } from '../../src/components/rebalance/PlanDetails.jsx';
import { TradesList } from '../../src/components/TradesList.jsx';

afterEach(cleanup);

const review = {
  plan_id: 'reviewed-id', positions_as_of: '2026-09-04', quotes_as_of: '2026-09-04',
  export_blockers: [], warnings: ['Provisional Canadian inputs'],
  review_instructions: ['Match the exact lots before selling.'],
  tax_scenarios: {us_incremental_tax_usd: 3231, ca: {
    low: {plan_gain_cad: 11076}, high: {plan_gain_cad: 32432},
    reference: {ca_incremental_tax_cad: 0},
  }},
};
const optimizer = {solver_status: 'optimal', review,
  harvest_sells: [{symbol: 'ETF', quantity: 2, value: 100, pnl: 20, lot_method: 'Specific lots'}], cash_buys: []};

test('company comparison displays the frozen mandate rather than post-fee targets', () => {
  const evidence = {
    packet: {inputs: {security_master: {entities: {'company:cedar': {name: 'Invented Cedar'}}}}},
    result: {within_band: true, band_usd: '55',
      before: {target_fund: 'VT', companies: {'company:cedar': {target_usd: '495', drift_usd: '305'}}},
      after: {companies: {'company:cedar': {target_usd: '494', drift_usd: '56'}}},
      fixed_target_drift_usd: {'company:cedar': '55'}},
  };
  render(<PlanDetails optimizer={{...optimizer, review: {...review, composition_review: evidence}}} />);
  const row = screen.getByText('Invented Cedar').closest('tr');
  expect(row.textContent).toContain('495');
  expect(row.textContent).toContain('305');
  expect(row.textContent).toContain('55');
  expect(row.textContent).not.toContain('494');
  expect(row.textContent).not.toContain('56');
  expect(screen.getByText('Within limit')).toBeTruthy();
});

test('trade list offers compact estimates and a separate details action', () => {
  const show = vi.fn();
  render(<TradesList optimizer={optimizer} activeTarget="equity96" onShowDetails={show} />);
  expect(screen.getByText('Tax estimate · before credits')).toBeTruthy();
  expect(screen.queryByText('Review assumptions and lots')).toBeNull();
  expect(screen.queryByText('Provisional Canadian inputs')).toBeNull();
  expect(screen.queryByText('Match the exact lots before selling.')).toBeNull();
  fireEvent.click(screen.getByRole('button', {name: /Assumptions & details/}));
  expect(show).toHaveBeenCalledOnce();
  const url = screen.getByRole('link', {name: /Sell Orders/}).getAttribute('href');
  expect(url).toContain('plan_id=reviewed-id');
  expect(url).toContain('target=equity96');
});

test('export blockers remain visible and hide order downloads', () => {
  render(<TradesList optimizer={{...optimizer, review: {...review, export_blockers: ['Refresh quotes']}}} onShowDetails={() => {}} />);
  expect(screen.getByRole('status').textContent).toContain('1 export issues');
  expect(screen.getByRole('button', {name: /Review issues/})).toBeTruthy();
  expect(screen.queryByRole('link', {name: /Sell Orders/})).toBeNull();
});

test('details preserve sources and warnings without repeating them', () => {
  const {container} = render(<PlanDetails optimizer={optimizer} tax={{warnings: ['Provisional Canadian inputs']}} activeTarget="equity96" portfolio={{
    non_tradable_holdings: ['HOLX.CVR'], changes_label: 'Performance needs dated NAV.',
    ytd_activity: {
      sale_count: 1, closed_lot_count: 2, source: '2026-09-04.activity.csv',
      dividend_cash: 5, lot_pnl: -50, closing_adjustments: 20, parent_pnl: -30,
      tax_character_verified: true, reported_short_term: -80, reported_long_term: 60,
      summary_only: [{symbol: 'EVENT', short_term: 0, long_term: 10}],
      forex_pnl: 7, broker_interest: 2, resolution: 'Broker character reconciles.',
    },
  }} />);
  expect(screen.getAllByText('Provisional Canadian inputs')).toHaveLength(1);
  expect(screen.getByText('Explicit wash-sale adjustments')).toBeTruthy();
  expect(screen.getByText('EVENT: summary-only gain')).toBeTruthy();
  expect(screen.getByText('Broker stock short-term net')).toBeTruthy();
  expect(screen.queryByText('Opening-trade adjustments')).toBeNull();
  expect(screen.getByText('Authored basis scenarios; not guaranteed bounds')).toBeTruthy();
  expect(container.querySelectorAll('details[open]')).toHaveLength(0);
  expect(screen.getByRole('link', {name: /Download plan/}).getAttribute('href')).toContain('plan_id=reviewed-id');
});

test('issues open automatically in details and missing taxes do not become zero', () => {
  const {container} = render(<PlanDetails optimizer={{review: {...review, tax_scenarios: null, export_blockers: ['Refresh quotes']}}} />);
  expect(container.querySelector('details[open]').textContent).toContain('Refresh quotes');
  expect(screen.queryByText('C$0')).toBeNull();
});

test('Canadian losses retain their sign in the scenario range', () => {
  render(<PlanDetails optimizer={{review: {...review, tax_scenarios: {
    ...review.tax_scenarios, ca: {...review.tax_scenarios.ca, low: {plan_gain_cad: -15000}},
  }}}} />);
  expect(screen.getByText('-C$15,000 to C$32,432')).toBeTruthy();
  expect(screen.getByText('C$0')).toBeTruthy();
});
