import { render, screen, cleanup } from '@testing-library/preact';
import { afterEach, expect, test } from 'vitest';
import { Verdict } from '../../src/components/Verdict.jsx';

afterEach(cleanup);

test('keeps the headline focused and does not revive a holdings backcast', () => {
  render(<Verdict portfolio={{
    total_value: 10000, changes: {ytd: 1000},
    ytd_activity: {sale_count: 2, source: 'broker.csv'},
    non_tradable_holdings: ['HOLX.CVR'],
  }} optimizer={{solver_status: 'optimal'}} />);
  expect(screen.getByRole('heading', {level: 1}).textContent).toContain('10,000');
  expect(screen.queryByText(/10\.0%/)).toBeNull();
  expect(screen.queryByText(/broker.csv|closed lots|HOLX.CVR/)).toBeNull();
});
