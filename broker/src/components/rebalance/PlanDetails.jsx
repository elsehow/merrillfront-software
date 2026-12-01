import { fmt, fmtSigned, fmtCad } from '../../lib/format.js';
import { CompanyDrift } from './CompanyDrift.jsx';

function Notes({ title, items, open = false }) {
  const unique = [...new Set((items || []).filter(Boolean))];
  if (!unique.length) return null;
  return <details class="plan-notes" open={open}>
    <summary>{title}<span>{unique.length}</span></summary>
    <ul>{unique.map(item => <li key={item}>{item}</li>)}</ul>
  </details>;
}

export function PlanDetails({ optimizer, portfolio, tax, activeTarget, asOf = null }) {
  const review = optimizer?.review;
  const scenario = review?.tax_scenarios;
  const activity = portfolio?.ytd_activity;
  const params = new URLSearchParams({ target: activeTarget, plan_id: review?.plan_id || '' });
  if (asOf) params.set('as_of', asOf);
  const blockers = review?.export_blockers || [];
  const warnings = [...(tax?.warnings || []), ...(review?.warnings || [])]
    .filter(w => !blockers.includes(w));

  return <section class="section plan-details" aria-labelledby="plan-details-title">
    <div class="plan-details-heading">
      <div>
        <h1 id="plan-details-title" tabIndex={-1}>Plan details</h1>
        <p>Tax estimates, source data and execution notes.</p>
      </div>
      {review && <a class="moves-cta-btn" href={`/api/plan/review?${params}`}>Download plan + lots</a>}
    </div>

    {scenario?.ca && <>
      <div class="plan-metrics">
        <div><span>Additional US tax</span><strong>{fmtSigned(scenario.us_incremental_tax_usd)}</strong><small>USD · before credits</small></div>
        <div><span>Additional Canadian tax</span><strong>{fmtCad(scenario.ca.reference.ca_incremental_tax_cad)}</strong><small>CAD · reference estimate, before credits</small></div>
        <div><span>Canadian gain estimate</span><strong>{fmtCad(scenario.ca.low.plan_gain_cad)} to {fmtCad(scenario.ca.high.plan_gain_cad)}</strong><small>Authored basis scenarios; not guaranteed bounds</small></div>
      </div>
      <p class="plan-details-note">Canadian costs and YTD gains remain provisional. An available order download does not verify the remaining tax assumptions.</p>
    </>}

    <CompanyDrift evidence={review?.composition_review} />
    <Notes title="Export issues" items={blockers} open />
    <Notes title="Tax assumptions" items={warnings} />
    <Notes title="Before trading" items={review?.review_instructions} />
    <Notes title="Model assumptions" items={[
      'The wealth comparison assumes no later trades or withdrawals and excludes foreign-tax credits. Its path percentages describe the model, not confidence in the decision.',
    ]} />

    <div class="plan-source-dates">
      {scenario?.engine_receipt?.after?.engine === 'merrillfront-tax' && <span>Tax engine <strong>Merrillfront</strong></span>}
      <span>Positions <strong>{review?.positions_as_of || portfolio?.export_date || 'Unavailable'}</strong></span>
      <span>Oldest quote <strong>{review?.quotes_as_of || portfolio?.price_as_of || 'Unavailable'}</strong></span>
    </div>

    {activity && <details class="plan-notes plan-activity">
      <summary>YTD activity and reconciliation<span>{activity.sale_count} sales</span></summary>
      <p>{activity.closed_lot_count} closed lots · {activity.first_trade} to {activity.last_trade}</p>
      <p>Source: {activity.source}</p>
      <dl class="plan-activity-totals">
        <div><dt>Dividend cash</dt><dd>{fmt(activity.dividend_cash)}</dd></div>
        {activity.broker_interest != null && <div><dt>Broker interest, USD equivalent</dt><dd>{fmt(activity.broker_interest)}</dd></div>}
        {activity.forex_pnl != null && <div><dt>Forex P&amp;L, tax treatment pending</dt><dd>{fmtSigned(activity.forex_pnl)}</dd></div>}
      </dl>
      <table><caption>Realized P&amp;L reconciliation · USD</caption><tbody>
        <tr><td>Closed-lot subtotal</td><td class="num">{fmtSigned(activity.lot_pnl)}</td></tr>
        <tr><td>{activity.tax_character_verified ? 'Explicit wash-sale adjustments' : 'Closing-trade adjustments'}</td><td class="num">{fmtSigned(activity.closing_adjustments)}</td></tr>
        {!activity.tax_character_verified && <>
          <tr><td>Opening-trade adjustments</td><td class="num">{fmtSigned(activity.opening_adjustments)}</td></tr>
          <tr><td>Other trade adjustments</td><td class="num">{fmtSigned(activity.other_adjustments)}</td></tr>
        </>}
        <tr><td>Trade-summary total</td><td class="num">{fmtSigned(activity.parent_pnl)}</td></tr>
        {activity.summary_only?.map(g => <tr key={g.symbol}><td>{g.symbol}: summary-only gain</td><td class="num">{fmtSigned(g.short_term + g.long_term)}</td></tr>)}
        {activity.tax_character_verified && <>
          <tr><td>Broker stock short-term net</td><td class="num">{fmtSigned(activity.reported_short_term)}</td></tr>
          <tr><td>Broker stock long-term net</td><td class="num">{fmtSigned(activity.reported_long_term)}</td></tr>
        </>}
      </tbody></table>
      <p>{activity.resolution}</p>
      <p>{portfolio.changes_label}</p>
    </details>}
    {portfolio?.non_tradable_holdings?.length > 0 && <p class="plan-details-note">{portfolio.non_tradable_holdings.join(', ')}: non-tradable rights retained at the broker’s carrying value; excluded from orders.</p>}
    <a class="plan-source-link" href="/api/source-requirements" download>Data needed to resolve the remaining assumptions ↗</a>
  </section>;
}
