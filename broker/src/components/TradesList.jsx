import { Table } from './shared/Table.jsx';
import { fmt, fmtSigned, fmtCad, signClass } from '../lib/format.js';

const SELL_HEADERS = [
  { key: 'symbol', label: 'Symbol' },
  { key: 'quantity', label: 'Shares', num: true },
  { key: 'value', label: 'Est. Value', num: true, dollar: true },
  { key: 'pnl', label: 'P&L', num: true, signed: true },
  { key: 'lot_method', label: 'Lot instructions' },
];

const BUY_HEADERS = [
  { key: 'symbol', label: 'Symbol' },
  { key: 'asset_class', label: 'Class' },
  { key: 'shares', label: 'Shares', num: true },
  { key: 'limit_price', label: 'Limit', num: true, fmt: v => '$' + v.toFixed(2) },
  { key: 'dollars', label: 'Est. Cost', num: true, dollar: true },
];

export function TradesList({ optimizer, activeTarget, foreignCash, onShowDetails, asOf = null }) {
  if (!optimizer || optimizer.solver_status !== 'optimal') return null;

  const opt = optimizer;
  const hs = opt.harvest_stats;
  const review = opt.review;
  const params = new URLSearchParams({ target: activeTarget, plan_id: review?.plan_id || '' });
  if (asOf) params.set('as_of', asOf);
  const blocked = !review || review.export_blockers?.length > 0;
  const hasSells = opt.harvest_sells && opt.harvest_sells.length > 0;
  const hasBuys = opt.cash_buys && opt.cash_buys.length > 0;
  // Non-USD balances are counted as buying power but can't settle a USD
  // stock order until they're converted.
  const foreignEntries = Object.entries(foreignCash || {}).filter(([, a]) => a > 0);



  const sellPnl = hasSells ? opt.harvest_sells.reduce((s, r) => s + (r.pnl || 0), 0) : 0;
  const buyTotal = hasBuys ? opt.cash_buys.reduce((s, r) => s + (r.dollars || 0), 0) : 0;

  return (
    <>
      <div class={`trade-plan-summary${blocked ? ' trade-plan-summary--blocked' : ''}`}>
        <div>
          {blocked ? <span role="status">{review?.export_blockers?.length || ''} {review ? 'export issues to resolve' : 'Plan review unavailable'}</span>
            : <>
              <span>Tax estimate · before credits</span>
              {review.tax_scenarios?.ca && <strong>US {fmtSigned(review.tax_scenarios.us_incremental_tax_usd)} <span>·</span> CA {fmtCad(review.tax_scenarios.ca.reference.ca_incremental_tax_cad)}</strong>}
            </>}
        </div>
        <button type="button" class="plan-details-link" onClick={onShowDetails}>{blocked ? 'Review issues' : 'Assumptions & details'} ↗</button>
      </div>
      {!hasSells && !hasBuys && <p>No trades selected under these assumptions.</p>}
      {hasSells && (
        <div class="moves-section">
          <div class="moves-section-header">
            <h2>Sell</h2>
            <div class="moves-section-summary">
              <span class="moves-section-count">{opt.harvest_sells.length} positions</span>
              <span class="moves-section-sep">&middot;</span>
              <span class={signClass(sellPnl)}>{fmtSigned(sellPnl)} P&L</span>
              {hs && hs.stock_count !== hs.remaining_stock_count && (
                <>
                  <span class="moves-section-sep">&middot;</span>
                  <span class="moves-section-count">
                    {hs.stock_count} <span class="moves-arrow">&rarr;</span> {hs.remaining_stock_count} stocks
                  </span>
                </>
              )}
            </div>
          </div>
          <Table headers={SELL_HEADERS} rows={opt.harvest_sells} />
          {opt.harvest_sells.flatMap(r => r.warnings || []).map(w => <p class="moves-fx-note" key={w}>{w}</p>)}
        </div>
      )}

      {hasSells && hasBuys && (
        <div class="moves-flow">
          <div class="moves-flow-line" />
          <span class="moves-flow-label">reinvest proceeds</span>
          <div class="moves-flow-line" />
        </div>
      )}

      {hasBuys && (
        <div class="moves-section">
          <div class="moves-section-header">
            <h2>Buy</h2>
            <div class="moves-section-summary">
              <span class="moves-section-count">{opt.cash_buys.length} positions</span>
              <span class="moves-section-sep">&middot;</span>
              <span>{fmt(buyTotal)}</span>
            </div>
          </div>
          <Table headers={BUY_HEADERS} rows={opt.cash_buys} />
        </div>
      )}

      {hasBuys && foreignEntries.length > 0 && (
        <p class="moves-fx-note">
          Buying power includes{' '}
          {foreignEntries.map(([code, amt], i) => (
            <span key={code}>
              {i > 0 && ' and '}
              <strong>{amt.toLocaleString(undefined, { maximumFractionDigits: 0 })} {code}</strong>
            </span>
          ))}
          . Convert to USD on IDEALPRO before submitting the buy basket — the
          basket contains stock orders only. After conversion, import updated exports; buy downloads must fit the current USD cash balance.
        </p>
      )}

      {!blocked && (hasSells || hasBuys) && (
        <div class="moves-cta">
          {hasSells && (
            <a
              href={`/api/basket/sells?${params}`}
              class="moves-cta-btn"
            >
              &darr; Sell Orders + Specific Lots ({opt.harvest_sells.length})
            </a>
          )}
          {hasBuys && (
            <a
              href={`/api/basket/buys?${params}`}
              class="moves-cta-btn"
            >
              &darr; Buy Basket ({opt.cash_buys.length})
            </a>
          )}
        </div>
      )}
    </>
  );
}
