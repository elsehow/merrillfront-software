import { useQuery } from '@tanstack/react-query';
import { fetchJson } from './_fetch.js';

/**
 * @returns {import('@tanstack/react-query').UseQueryResult<import('../types/generated/api').PortfolioView>}
 */
export function usePortfolio() {
  return useQuery({
    queryKey: ['portfolio'],
    queryFn: () => fetchJson('/api/portfolio'),
  });
}
