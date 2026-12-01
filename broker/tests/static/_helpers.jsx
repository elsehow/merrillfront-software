import { QueryClient, QueryClientProvider } from '@tanstack/react-query';
import { LocationProvider } from 'preact-iso';
import { render } from '@testing-library/preact';

/**
 * Render a component with the providers Shell normally provides:
 * QueryClientProvider (TanStack Query) and LocationProvider (preact-iso).
 *
 * Pass `url` to seed the location. Pass `seed` to pre-populate the query
 * cache (object keyed by query-key array → data) — handy for testing
 * components that depend on query results without mocking fetch.
 */
export function renderWithProviders(ui, { url = '/', seed = {} } = {}) {
  if (url) window.history.pushState({}, '', url);

  const queryClient = new QueryClient({
    defaultOptions: {
      queries: { retry: false, gcTime: 0, staleTime: Infinity },
    },
  });
  for (const [key, data] of Object.entries(seed)) {
    queryClient.setQueryData(JSON.parse(key), data);
  }

  return {
    queryClient,
    ...render(
      <QueryClientProvider client={queryClient}>
        <LocationProvider>{ui}</LocationProvider>
      </QueryClientProvider>,
    ),
  };
}

/** Build a `seed` object key from an array query-key. */
export const seedKey = (key) => JSON.stringify(key);
