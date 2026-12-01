import { useEffect, useState, useCallback } from 'preact/hooks';
import { ThemeContext } from './lib/theme.js';
import { useConfig } from './queries/useConfig.js';
import { ErrorBoundary } from './components/ErrorBoundary.jsx';
import { RebalanceView } from './components/rebalance/RebalanceView.jsx';
import { TopControls } from './components/TopControls.jsx';

function getSystemTheme() {
  return window.matchMedia('(prefers-color-scheme: light)').matches ? 'light' : 'dark';
}

function getInitialTheme() {
  const saved = localStorage.getItem('theme');
  return saved || getSystemTheme();
}

/**
 * Top-level entry: wraps Shell in an ErrorBoundary and a BootGate that blocks
 * rendering until /api/config has loaded — the rebalancer needs the target
 * allocation name before it can fetch anything.
 */
export function App() {
  return (
    <ErrorBoundary>
      <BootGate>
        <Shell />
      </BootGate>
    </ErrorBoundary>
  );
}

function BootGate({ children }) {
  const config = useConfig();
  if (config.isPending) {
    return <div id="app"><p class="loading">Loading...</p></div>;
  }
  if (config.isError) {
    throw new Error(`Config fetch failed: ${config.error?.message ?? config.error}`);
  }
  return children;
}

function Shell() {
  const [theme, setTheme] = useState(getInitialTheme);

  const toggleTheme = useCallback(() => {
    setTheme(prev => {
      const next = prev === 'dark' ? 'light' : 'dark';
      localStorage.setItem('theme', next);
      return next;
    });
  }, []);

  useEffect(() => {
    document.documentElement.setAttribute('data-theme', theme);
  }, [theme]);

  useEffect(() => {
    const mq = window.matchMedia('(prefers-color-scheme: light)');
    const handler = () => {
      if (!localStorage.getItem('theme')) setTheme(getSystemTheme());
    };
    mq.addEventListener('change', handler);
    return () => mq.removeEventListener('change', handler);
  }, []);

  return (
    <ThemeContext.Provider value={theme}>
      <div class="grain" />
      <div class="app-layout">
        <TopControls theme={theme} onToggleTheme={toggleTheme} />
        <main class="main-content">
          <RebalanceView />
        </main>
      </div>
    </ThemeContext.Provider>
  );
}
