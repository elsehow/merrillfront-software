import { fmt } from '../lib/format.js';
import { Tooltip } from './shared/Tooltip.jsx';

export function Verdict({ portfolio, tax, optimizer, rows }) {
  if (!portfolio) return null;

  const hs = optimizer?.harvest_stats;
  const hasTrades = optimizer && optimizer.solver_status === 'optimal' &&
    ((optimizer.harvest_sells?.length || 0) + (optimizer.cash_buys?.length || 0)) > 0;

  let callText = '';
  if (hasTrades && hs) {
    const parts = [];
    if (hs.total_losses_harvested > 0) {
      parts.push(`harvest ${fmt(hs.total_losses_harvested)} in losses`);
    }
    if (hs.stock_count !== hs.remaining_stock_count) {
      parts.push(`consolidate ${hs.stock_count} → ${hs.remaining_stock_count} positions`);
    }
    const nBuys = optimizer.cash_buys?.length || 0;
    if (nBuys > 0 && hs.total_losses_harvested === 0) {
      parts.push(`deploy cash into ${nBuys} position${nBuys > 1 ? 's' : ''}`);
    }
    callText = parts.join(' · ');
  } else {
    callText = optimizer?.solver_status === 'optimal' ? 'No trades selected under these assumptions' : 'Planning result unavailable';
  }

  const ex = tax?.exit_scenarios;

  return (
    <div class="verdict">
      <div class="verdict-main">
        <div class="verdict-value-row">
          {portfolio.price_as_of ? (
            <Tooltip content={`Oldest tradable-security quote: ${portfolio.price_as_of}. Positions: ${portfolio.export_date || "date unavailable"}. Non-tradable rights retain their dated broker carrying value.`}>
              <h1 class="verdict-value">{fmt(portfolio.total_value)}</h1>
            </Tooltip>
          ) : (
            <h1 class="verdict-value">{fmt(portfolio.total_value)}</h1>
          )}
        </div>
        <div class="verdict-call">{callText}</div>

      </div>
      <div class="verdict-aside">
        {/* Two exits, two costs. Both are incremental over the tax the
            year carries anyway, and both cover this brokerage book only —
            retirement accounts, deferred comp, the BC company and the
            renunciation fee sit outside. See src/planner/exit_tax.py. */}
        {ex && (
          <Tooltip
            placement="bottom-end"
            content={
              <>
                <div class="tt-title">Renounce US citizenship — IRC §877A</div>
                <div class="tt-row"><span>Deemed sale, net built-in gain</span><span>{fmt(ex.us_net_builtin_gain_usd)}</span></div>
                <div class="tt-row"><span>§877A exclusion applied</span><span>−{fmt(ex.us_exclusion_applied_usd)}</span></div>
                <div class="tt-row"><span>Taxable, long-term</span><span>{fmt(ex.us_taxable_lt_usd)}</span></div>
                <div class="tt-row"><span>Taxable, short-term</span><span>{fmt(ex.us_taxable_st_usd)}</span></div>
                <div class="tt-row"><span>of which NIIT (§1411)</span><span>{fmt(ex.us_niit_usd)}</span></div>
                <div class="tt-row"><span>Cost to renounce</span><span>{fmt(ex.us_expatriation_tax_usd)}</span></div>
                <div class="tt-note">
                  Assumes covered-expatriate status. Canada does not
                  recognize the deemed sale, so no Canadian credit and no
                  CAD ACB step-up. Other accounts, deferred compensation, fees and later gift/estate taxes are outside this estimate.
                </div>
              </>
            }
          >
            <div class="verdict-drift">
              <span class="verdict-drift-label">US covered-expatriate scenario: this account</span>
              <span class="verdict-drift-value">≈ {fmt(ex.us_expatriation_tax_usd)}</span>
            </div>
          </Tooltip>
        )}
        {ex && (
          <Tooltip
            placement="bottom-end"
            content={
              <>
                <div class="tt-title">Cease Canadian residence — ITA 128.1(4)</div>
                <div class="tt-row"><span>Deemed disposition, gross</span><span>+C{fmt(ex.ca_deemed_gain_cad)}</span></div>
                <div class="tt-row"><span>Taxable after inclusion &amp; bank</span><span>C{fmt(ex.ca_taxable_gain_cad)}</span></div>
                <div class="tt-row"><span>Net-capital-loss bank</span><span>C{fmt(ex.ca_bank_remaining_cad)}</span></div>
                <div class="tt-row"><span>Bank after departure</span><span>C{fmt(ex.ca_bank_after_cad)}</span></div>
                <div class="tt-row"><span>Cost to expatriate</span><span>C{fmt(ex.ca_departure_tax_cad)} · {fmt(ex.ca_departure_tax_usd)}</span></div>
                <div class="tt-note">
                  {ex.ca_departure_tax_cad > 0
                    ? 'The US does not recognize the deemed disposition, so no foreign tax credit offsets this and US basis does not step up. Treaty Art. XIII(7) can elect a matching US disposition. Form T1244 defers payment against security. '
                    : 'The net-capital-loss bank covers the whole deemed disposition. '}
                  Provisional CAD basis from merrillfront. Assumes all modeled property is subject to departure tax; residency duration, arrival-owned property exceptions and treaty elections require separate review.
                </div>
              </>
            }
          >
            <div class="verdict-drift">
              <span class="verdict-drift-label">CA departure scenario: this account</span>
              <span class="verdict-drift-value">
                {ex.ca_departure_tax_cad > 0 ? `≈ C${fmt(ex.ca_departure_tax_cad)}` : 'C$0 in reference scenario'}
              </span>
            </div>
          </Tooltip>
        )}
      </div>
    </div>
  );
}
