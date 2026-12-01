const money = new Intl.NumberFormat('en-US', {style: 'currency', currency: 'USD', maximumFractionDigits: 0});
const cents = new Intl.NumberFormat('en-US', {style: 'currency', currency: 'USD', minimumFractionDigits: 2});
const percent = new Intl.NumberFormat('en-US', {style: 'percent', maximumFractionDigits: 2});
const signed = value => `${Number(value) < 0 ? '−' : Number(value) > 0 ? '+' : ''}${money.format(Math.abs(Number(value)))}`;
const coverage = [
  ['mapped_company_usd', 'Mapped companies', 'mapped'],
  ['unidentified_published_stock_usd', 'Unidentified stocks', 'unidentified'],
  ['outside_published_stock_basis_usd', 'Outside stock basis', 'outside'],
  ['missing_source_usd', 'Missing source / identity', 'missing'],
];
function el(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

export function mount(data, root = document) {
  if (data.schema_version !== 1 || data.proposal.status !== 'blocked'
      || data.proposal.after !== null || data.proposal.after_holdings !== null
      || data.proposal.transfer !== null || data.proposal.recommendation_eligible
      || data.proposal.candidates_evaluated !== 0) throw new Error('Unsupported proposal snapshot');
  const $ = id => root.getElementById(id);
  const state = {mode: 'identifiers', companyPage: 0, holdingPage: 0};
  const initial = data.views.identifiers.projection;
  const total = Number(initial.portfolio_usd);
  const equity = Number(initial.equity.actual_usd);
  $('evaluated').textContent = new Date(`${data.evaluated_on}T12:00:00Z`).toLocaleDateString('en-US', {month: 'short', day: 'numeric', year: 'numeric', timeZone: 'UTC'});
  for (const [label, value, note] of [
    ['Initial portfolio', total, `${data.holdings.length} positions · original balances`],
    ['Stocks', equity, `${percent.format(equity / total)} of portfolio`],
    ['Bonds', initial.bonds.actual_usd, `${percent.format(Number(initial.bonds.actual_usd) / total)} of portfolio`],
    ['Cash', initial.cash.actual_usd, `${percent.format(Number(initial.cash.actual_usd) / total)} of portfolio`],
  ]) {
    const card = el('div', undefined, 'metric');
    card.append(el('span', label), el('strong', money.format(value)), el('small', note));
    $('metrics').append(card);
  }
  $('equity-budget').textContent = money.format(equity);
  data.proposal.reasons.forEach(reason => $('native-reasons').append(el('li', reason)));
  $('source-note').textContent = `Holdings source dates: ${data.sources.map(s => `${s.symbol} ${s.as_of}`).join(' · ')}.`;
  $('denominator').textContent = initial.target_stock_denominator;
  $('target-gap').textContent = cents.format(initial.target_coverage.unidentified_published_stock_usd);
  $('weight-flags').textContent = `Published stocks with missing weights remain flagged in ${initial.actual_coverage.unweighted_stock_symbols.join(', ')} and the VT target.`;
  $('provenance').textContent = `Native source revision: ${data.source_revision}. Source manifest SHA-256: ${data.source_manifest_sha256}.`;

  function paginate(rows, type, render) {
    const pageKey = `${type}Page`;
    state[pageKey] = Math.min(state[pageKey], Math.max(0, Math.ceil(rows.length / 20) - 1));
    const start = state[pageKey] * 20;
    const body = $(`${type}-rows`);
    body.replaceChildren(...rows.slice(start, start + 20).map(render));
    if (!rows.length) {
      const tr = el('tr'), td = el('td', 'No matching entries. Try another search.');
      td.colSpan = type === 'company' ? 5 : 4;
      tr.append(td); body.append(tr);
    }
    $(`${type}-count`).textContent = rows.length ? `${start + 1}–${Math.min(start + 20, rows.length)} of ${rows.length.toLocaleString()}` : '0 matches';
    $(`${type}-prev`).disabled = start === 0;
    $(`${type}-next`).disabled = start + 20 >= rows.length;
  }

  function companies() {
    return Object.entries(data.views[state.mode].projection.companies)
      .map(([id, values]) => ({id, name: data.company_names[id] || id, ...values}))
      .sort((a, b) => Math.abs(Number(b.drift_usd)) - Math.abs(Number(a.drift_usd)));
  }
  function renderCompanies() {
    const query = $('company-search').value.trim().toLowerCase();
    const direction = $('direction').value;
    const rows = companies().filter(r => `${r.name} ${r.id}`.toLowerCase().includes(query)
      && (direction === 'all' || (direction === 'over' ? Number(r.drift_usd) > 0 : Number(r.drift_usd) < 0)));
    paginate(rows, 'company', r => {
      const tr = el('tr'), name = el('td');
      name.append(el('strong', r.name), el('small', r.id));
      const drift = el('td', signed(r.drift_usd), Number(r.drift_usd) < 0 ? 'negative' : 'positive');
      tr.append(name, el('td', cents.format(r.actual_usd)), el('td', cents.format(r.target_usd)), drift,
        el('td', `${Number(r.drift_weight) > 0 ? '+' : ''}${(Number(r.drift_weight) * 100).toFixed(3)}`));
      return tr;
    });
  }
  function renderMode() {
    for (const mode of ['identifiers', 'estimates']) $(mode).setAttribute('aria-pressed', String(state.mode === mode));
    const projection = data.views[state.mode].projection;
    $('coverage-title').textContent = `${percent.format(Number(projection.actual_coverage.mapped_company_usd) / equity)} of stock dollars mapped`;
    $('mode-note').textContent = state.mode === 'identifiers' ? 'Source identifier mappings' : 'Includes unconfirmed ticker / country mappings';
    $('coverage-bar').replaceChildren(); $('coverage-legend').replaceChildren();
    for (const [key, label, style] of coverage) {
      const value = Number(projection.actual_coverage[key]);
      const segment = el('span', undefined, style);
      segment.style.width = `${value / equity * 100}%`;
      $('coverage-bar').append(segment);
      const item = el('div');
      const heading = el('span'); heading.append(el('i', undefined, `dot ${style}`), document.createTextNode(label));
      item.append(heading, el('strong', money.format(value)));
      $('coverage-legend').append(item);
    }
    const top = companies().slice(0, 10);
    const max = Math.max(...top.map(r => Math.abs(Number(r.drift_usd))), 1);
    $('drift-chart').replaceChildren(...top.map(row => {
      const r = el('div', undefined, 'chart-row');
      const label = el('span', row.name, 'chart-name'); label.title = row.name;
      const track = el('div', undefined, 'drift-track');
      const value = Number(row.drift_usd);
      const bar = el('span', undefined, value < 0 ? 'under' : 'over');
      bar.style.width = `${Math.abs(value) / max * 49}%`;
      if (value < 0) bar.style.right = '50%'; else bar.style.left = '50%';
      track.append(bar);
      r.append(label, track, el('strong', signed(value), value < 0 ? 'negative' : 'positive'));
      return r;
    }));
    renderCompanies();
  }
  function renderHoldings() {
    const query = $('holding-search').value.trim().toLowerCase();
    const rows = data.holdings.filter(r => `${r.symbol} ${data.holding_names[r.symbol] || ''} ${r.asset_class}`.toLowerCase().includes(query))
      .sort((a, b) => Number(b.value_usd) - Number(a.value_usd));
    paginate(rows, 'holding', r => {
      const tr = el('tr'), name = el('td');
      name.append(el('strong', r.symbol), el('small', data.holding_names[r.symbol] || (r.symbol === 'CASH' ? 'Cash balance' : 'Fund position')));
      tr.append(name, el('td', r.asset_class), el('td', cents.format(r.value_usd)), el('td', percent.format(Number(r.value_usd) / total)));
      return tr;
    });
  }
  for (const mode of ['identifiers', 'estimates']) $(mode).addEventListener('click', () => {state.mode = mode; state.companyPage = 0; renderMode();});
  for (const type of ['company', 'holding']) {
    const render = type === 'company' ? renderCompanies : renderHoldings;
    $(`${type}-search`).addEventListener('input', () => {state[`${type}Page`] = 0; render();});
    for (const [action, offset] of [['prev', -1], ['next', 1]]) $(`${type}-${action}`).addEventListener('click', () => {state[`${type}Page`] += offset; render();});
  }
  $('direction').addEventListener('change', () => {state.companyPage = 0; renderCompanies();});
  renderMode(); renderHoldings();
  $('loading').hidden = true; $('report').hidden = false;
}

if (typeof document !== 'undefined' && !globalThis.__VT_PREVIEW_TEST__) {
  fetch('./data.json').then(response => {
    if (!response.ok) throw new Error(`Snapshot request failed (${response.status})`);
    return response.json();
  }).then(data => mount(data)).catch(error => {
    document.getElementById('loading').textContent = `The saved snapshot could not be displayed. ${error.message}`;
  });
}
