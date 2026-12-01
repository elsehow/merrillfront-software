import { get, set, del } from 'idb-keyval';
import { createAsyncStoragePersister } from '@tanstack/query-async-storage-persister';

/**
 * IndexedDB-backed persister for the TanStack QueryClient. Wired in main.jsx
 * via <PersistQueryClientProvider>. Every persisted query is stored in a
 * single IDB blob keyed by `ibkr-transition-query-cache`.
 *
 * Bump `buster` in main.jsx if a stored shape changes incompatibly — clears
 * everything for all users.
 */
export const queryPersister = createAsyncStoragePersister({
  storage: {
    getItem: (key) => get(key),
    setItem: (key, value) => set(key, value),
    removeItem: (key) => del(key),
  },
  key: 'ibkr-transition-query-cache',
  throttleTime: 1000,
});
