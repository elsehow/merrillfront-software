/**
 * Type-only smoke tests for the JSDoc + api.d.ts inference chain.
 *
 * Runs under `tsc --checkJs --noEmit` (= `make typecheck`). Each function
 * exercises one typed query/mutation hook: valid field accesses must compile,
 * @ts-expect-error lines must remain real type errors. If a hook stops being
 * typed, the @ts-expect-error directive becomes "unused" → tsc fails.
 *
 * This file is never imported and never runs.
 */

import { usePortfolio } from '../../src/queries/usePortfolio.js';
import { useRebalance } from '../../src/queries/useRebalance.js';
import { useConfig } from '../../src/queries/useConfig.js';
import { useRefreshPrices } from '../../src/queries/useRefreshPrices.js';

// eslint-disable-next-line no-unused-vars
function _typeSmokeConfig() {
  const { data } = useConfig();
  /** @type {string | undefined} */
  const _default = data?.default_allocation;
  // @ts-expect-error -- ConfigPayload has no `bogus` field
  const _bogus = data?.bogus;
  return [_default, _bogus];
}

// eslint-disable-next-line no-unused-vars
function _typeSmokePortfolio() {
  const { data } = usePortfolio();
  /** @type {number | undefined} */
  const _total = data?.total_value;
  // @ts-expect-error -- PortfolioView has no `wealth` field
  const _bogus = data?.wealth;
  return [_total, _bogus];
}

// eslint-disable-next-line no-unused-vars
function _typeSmokeRebalance() {
  const { rows, tax, optimizer } = useRebalance('target');
  /** @type {number | undefined} */
  const _firstActual = rows?.[0]?.actual_pct;
  /** @type {number | undefined} */
  const _totalTax = tax?.total_tax;
  /** @type {string | undefined} */
  const _solver = optimizer?.solver_status;
  // @ts-expect-error -- AllocationRowView has no `weight` field
  const _bogus = rows?.[0]?.weight;
  return [_firstActual, _totalTax, _solver, _bogus];
}

// eslint-disable-next-line no-unused-vars
function _typeSmokeRefreshPrices() {
  const m = useRefreshPrices();
  // mutateAsync returns Promise<RefreshPricesAck>
  return m.mutateAsync().then(ack => ack.ok);
}
