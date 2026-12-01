import { useMutation, useQueryClient } from '@tanstack/react-query';
import { fetchJson } from './_fetch.js';

/**
 * @returns {import('@tanstack/react-query').UseMutationResult<import('../types/generated/api').RefreshPricesAck, Error, void>}
 */
export function useRefreshPrices() {
  const queryClient = useQueryClient();
  return useMutation({
    mutationFn: () => fetchJson('/api/refresh-prices', { method: 'POST' }),
    onSuccess: () => {
      queryClient.invalidateQueries({ queryKey: ['portfolio'] });
      queryClient.invalidateQueries({ queryKey: ['rebalance'] });
      queryClient.invalidateQueries({ queryKey: ['household-comparison'] });
    },
  });
}
