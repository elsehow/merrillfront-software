import { useRefreshPrices } from '../queries/useRefreshPrices.js';
import { Tooltip } from './shared/Tooltip.jsx';

// Floating top-right control cluster; theme is owned by App.
export function TopControls({ theme, onToggleTheme }) {
  const refreshPrices = useRefreshPrices();
  const busy = refreshPrices.isPending;

  return (
    <div class="top-controls">
      <Tooltip content="Refresh prices from IBKR" placement="bottom-end">
        <button
          class={`top-controls-refresh ${busy ? 'refreshing' : ''}`}
          onClick={() => refreshPrices.mutate()}
          disabled={busy}
        >
          <svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2">
            <path d="M1 4v6h6M23 20v-6h-6" />
            <path d="M20.49 9A9 9 0 0 0 5.64 5.64L1 10m22 4l-4.64 4.36A9 9 0 0 1 3.51 15" />
          </svg>
        </button>
      </Tooltip>
      <button class="top-controls-theme" onClick={onToggleTheme}>
        {theme === 'dark' ? '☀' : '☾'}
      </button>
    </div>
  );
}
