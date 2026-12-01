import { QueryClient } from '@tanstack/react-query';

/**
 * App-wide QueryClient. Configured for heavy-data dashboards:
 *   - staleTime: 0 — show stale immediately, background-refetch on mount
 *   - gcTime: 5 min — keep unmounted query data around briefly for view switches
 *   - refetchOnWindowFocus: false — the data is expensive, don't churn on tab focus
 *   - retry: 1 — Flask debug-reload occasionally causes a transient 500
 */
export const queryClient = new QueryClient({
  defaultOptions: {
    queries: {
      staleTime: 0,
      gcTime: 5 * 60 * 1000,
      refetchOnWindowFocus: false,
      retry: 1,
    },
  },
});
