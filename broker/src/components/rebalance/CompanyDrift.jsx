import { fmt, fmtSigned } from '../../lib/format.js';

export function CompanyDrift({ evidence }) {
  const result = evidence?.result;
  if (!result) return null;
  const companies = result.before.companies;
  const uncertainty = result.uncertainty;
  const rows = Object.entries(result.fixed_target_drift_usd)
    .sort(([a], [b]) => Math.abs(Number(companies[b]?.drift_usd || 0)) - Math.abs(Number(companies[a]?.drift_usd || 0)));
  const entities = evidence.packet.inputs.security_master?.entities || {};
  return <details class="plan-notes" open>
    <summary>Company drift from {result.before.target_fund}<span>{result.within_band ? 'Within limit' : 'Outside limit'}</span></summary>
    <p>Each company must stay within {fmt(Number(result.band_usd))} of its target. Targets use the portfolio value before trading; fees reduce cash. Values below include the finalized trades.</p>
    {uncertainty && <p>Unidentified stock exposure: {fmt(Number(uncertainty.actual_before_usd))} initially,
      {' '}{fmt(Number(uncertainty.actual_after_usd))} after trading; target {fmt(Number(uncertainty.target_usd))}.
      The explicit budget is {fmt(Number(uncertainty.maximum_usd))}. Limits include the worst-case placement of this exposure.
      {' '}{uncertainty.strict_improvement_certified ? 'Worst-case drift improves beyond the best possible initial drift.' : 'Improvement across all possible identities is not established.'}</p>}
    {result.before.target_basis === 'reported_stock_market_values_v1' && <p>Target weights use all provider-reported stock market values, including rows with blank percentage weights. Actual fund exposure still uses its published weights; derivatives and reserves are outside this stock-only target.</p>}
    <table>
      <caption>Largest initial differences · USD · {rows.length} companies</caption>
      <thead><tr><th>Company</th><th class="num">Target</th><th class="num">Initial drift</th><th class="num">{uncertainty ? 'Possible proposed drift' : 'Proposed drift'}</th></tr></thead>
      <tbody>{rows.slice(0, 20).map(([id, drift]) => <tr key={id}>
        <td>{entities[id]?.name || id}</td>
        <td class="num">{fmt(Number(companies[id]?.target_usd || 0))}</td>
        <td class="num">{fmtSigned(Number(companies[id]?.drift_usd || 0))}</td>
        <td class="num">{uncertainty ? uncertainty.company_drift_intervals_usd[id].map(value => fmtSigned(Number(value))).join(' to ') : fmtSigned(Number(drift))}</td>
      </tr>)}</tbody>
    </table>
    <p>{uncertainty ? 'Initial drift shows identified exposure only. Unknown companies are also included in the limit check.' : 'Complete company coverage required.'} The plan download includes all companies and frozen source evidence. Passing this check does not approve the trades.</p>
  </details>;
}
