import { useQuery } from '@tanstack/react-query';
import { fetchJson } from './_fetch.js';

// Config rarely changes mid-session, but the query cache persists to
// IndexedDB across sessions — an Infinity staleTime would pin a stale
// config (e.g. an old default_allocation) forever. A short staleTime keeps
// within-session renders cached while refetching on page load.
/**
 * @returns {import('@tanstack/react-query').UseQueryResult<import('../types/generated/api').ConfigPayload>}
 */
export function useConfig() {
  return useQuery({
    queryKey: ['config'],
    queryFn: () => fetchJson('/api/config'),
    staleTime: 60 * 1000,
  });
}
