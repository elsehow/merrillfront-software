import { useQueries } from '@tanstack/react-query';
import { fetchJson } from './_fetch.js';

// asOf threads to /api/optimizer for previewing trades on a different date —
// matters for wash-sale aging and lots crossing the long-term boundary.
/**
 * @param {string} target
 * @param {{ asOf?: string | null }} [opts]
 * @returns {{
 *   rows: import('../types/generated/api').AllocationRowView[] | undefined,
 *   tax: import('../types/generated/api').TaxView | undefined,
 *   optimizer: import('../types/generated/api').MovesView | undefined,
 *   isPending: boolean,
 *   isFetching: boolean,
 *   isError: boolean,
 *   error: string | undefined,
 * }}
 */
export function useRebalance(target, { asOf = null } = {}) {
  const optParams = new URLSearchParams({ target });
  if (asOf) optParams.set('as_of', asOf);
  const results = useQueries({
    queries: [
      {
        queryKey: ['rebalance', 'allocation', target],
        queryFn: () => fetchJson(`/api/allocation?target=${encodeURIComponent(target)}`),
        enabled: !!target,
      },
      {
        queryKey: ['rebalance', 'tax'],
        queryFn: () => fetchJson('/api/tax'),
      },
      {
        queryKey: ['rebalance', 'optimizer', target, asOf],
        queryFn: () => fetchJson(`/api/optimizer?${optParams.toString()}`),
        enabled: !!target,
      },
    ],
  });
  const [allocation, tax, optimizer] = results;
  return {
    rows: allocation.data,
    tax: tax.data,
    optimizer: optimizer.data,
    isPending: results.some(r => r.isPending),
    // True while any query refetches with old data still on screen —
    // the "showing stale numbers" window after a price refresh.
    isFetching: results.some(r => r.isFetching),
    isError: results.some(r => r.isError),
    error: results.find(r => r.error)?.error?.message,
  };
}
