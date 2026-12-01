import '@fontsource/dm-mono/latin-300.css';
import '@fontsource/dm-mono/latin-400.css';
import '@fontsource/dm-mono/latin-500.css';
import '@fontsource/dm-mono/latin-400-italic.css';
import '@fontsource/instrument-serif/latin-400.css';
import '@fontsource/instrument-serif/latin-400-italic.css';
import './components/rebalance/household.css';
import { render } from 'preact';
import { PersistQueryClientProvider } from '@tanstack/react-query-persist-client';
import { ReactQueryDevtools } from '@tanstack/react-query-devtools';
import { App } from './app.jsx';
import { queryClient } from './lib/queryClient.js';
import { queryPersister } from './lib/queryPersistence.js';

render(
  <PersistQueryClientProvider
    client={queryClient}
    persistOptions={{
      persister: queryPersister,
      buster: '3',
      maxAge: 7 * 24 * 60 * 60 * 1000, // 7 days
    }}
  >
    <App />
    <ReactQueryDevtools initialIsOpen={false} />
  </PersistQueryClientProvider>,
  document.getElementById('app'),
);
