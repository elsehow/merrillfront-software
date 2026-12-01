import { useIsMutating } from '@tanstack/react-query';
import { useEffect, useState } from 'preact/hooks';
import { PlanDetails } from './PlanDetails.jsx';
import { Verdict } from '../Verdict.jsx';
import { TradesList } from '../TradesList.jsx';
import { AllocationTable } from '../AllocationTable.jsx';
import { useConfig } from '../../queries/useConfig.js';
import { usePortfolio } from '../../queries/usePortfolio.js';
import { useRebalance } from '../../queries/useRebalance.js';
import { useAsOf } from '../../lib/url.js';

export function RebalanceView() {
  const [view, setView] = useState('rebalance');
  useEffect(() => {
    if (view === 'details') document.getElementById('plan-details-title')?.focus({ preventScroll: true });
  }, [view]);
  const showDetails = () => {
    setView('details');
    window.scrollTo({ top: 0, behavior: window.matchMedia?.('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth' });
  };
  const { data: config } = useConfig();
  const { data: portfolio } = usePortfolio();
  const activeTarget = config?.default_allocation || '';
  const asOf = useAsOf();
  const { rows, tax, optimizer, isFetching, isError, error } = useRebalance(activeTarget, { asOf });
  // Gray out the page from the moment refresh is pressed (mutation in
  // flight) until the re-fetched queries land — the visible numbers are
  // stale for that whole window, including the MIP re-solve.
  const stale = useIsMutating() > 0 || (isFetching && !!rows);

  if (isError) {
    return <section class="section" role="alert"><h2>Planning results unavailable</h2><p>{error || 'A required calculation failed. Refresh after resolving the source input.'}</p></section>;
  }

  if (!rows || !optimizer || !tax) {
    return (
      <section class="section">
        <div class="shimmer-wrap shimmer-active">
          <div class="skeleton-chart" />
          <div class="skeleton-chart skeleton-chart--short" />
        </div>
      </section>
    );
  }

  const review = optimizer.review;
  const issueCount = review && typeof review === 'object' && 'export_blockers' in review
    && Array.isArray(review.export_blockers) ? review.export_blockers.length : 0;

  return (
    <div class={stale ? 'content-stale' : ''}>
      <nav class="plan-view-nav" aria-label="Plan views">
        <button type="button" aria-pressed={view === 'rebalance'} onClick={() => setView('rebalance')}>Rebalance</button>
        <button type="button" aria-pressed={view === 'details'} onClick={showDetails}>Plan details{issueCount > 0 && <span class="plan-issue-count">{issueCount}</span>}</button>
      </nav>
      {view === 'details' ? <PlanDetails optimizer={optimizer} portfolio={portfolio} tax={tax} activeTarget={activeTarget} asOf={asOf} /> : <>
      <section class="section section-verdict">
        <Verdict portfolio={portfolio} tax={tax} optimizer={optimizer} rows={rows} />

      </section>

      <section class="section section-evidence">
        <div>
          <div class="evidence-trades">
            <TradesList
              optimizer={optimizer}
              activeTarget={activeTarget}
              asOf={asOf}
              foreignCash={portfolio?.foreign_cash}
              onShowDetails={showDetails}
            />
          </div>
        </div>
      </section>

      <section class="section section-tables">
        <AllocationTable rows={rows} postTradeAllocation={optimizer?.post_trade_allocation} />
      </section>
      </>}
    </div>
  );
}
