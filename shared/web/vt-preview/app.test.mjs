import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {JSDOM} from 'jsdom';
import {mount} from './app.mjs';

function setup() {
  const dom = new JSDOM(readFileSync(new URL('./index.html', import.meta.url), 'utf8'));
  globalThis.document = dom.window.document;
  const companies = Object.fromEntries(Array.from({length: 25}, (_, i) => [`id:${i}`, {
    actual_usd: '0', target_usd: String(i + 1), drift_usd: String(-i - 1), drift_weight: String((-i - 1) / 1000),
  }]));
  const projection = {
    portfolio_usd: '1000', equity: {actual_usd: '900'}, bonds: {actual_usd: '80'}, cash: {actual_usd: '20'},
    companies, target_stock_denominator: '0.98',
    actual_coverage: {mapped_company_usd: '600', unidentified_published_stock_usd: '250',
      outside_published_stock_basis_usd: '40', missing_source_usd: '10', unweighted_stock_symbols: ['DEMO']},
    target_coverage: {unidentified_published_stock_usd: '1'},
  };
  const estimated = structuredClone(projection);
  estimated.companies['id:0'] = {actual_usd: '40', target_usd: '1', drift_usd: '39', drift_weight: '0.039'};
  const data = {schema_version: 1, evaluated_on: '2026-10-28', holdings: [
    {symbol: 'DEMO', asset_class: 'Equity', value_usd: '900'},
    {symbol: 'BOND', asset_class: 'Bond', value_usd: '80'},
    {symbol: 'CASH', asset_class: 'Cash', value_usd: '20'},
  ], holding_names: {DEMO: '<img src=x onerror=alert(1)>'}, company_names: {'id:0': 'Example Company'},
  views: {identifiers: {projection}, estimates: {projection: estimated}}, sources: [],
  proposal: {status: 'blocked', after: null, after_holdings: null, transfer: null,
    recommendation_eligible: false, candidates_evaluated: 0, reasons: ['Incomplete coverage']}};
  return {dom, data, $: id => document.getElementById(id)};
}

test('switching identity modes changes drift but never manufactures a proposal', () => {
  const {data, $} = setup(); mount(data);
  assert.match($('company-rows').textContent, /−\$25/);
  $('estimates').click();
  assert.equal($('estimates').getAttribute('aria-pressed'), 'true');
  assert.match($('company-rows').textContent, /Example Company.*\+\$39/s);
  assert.match($('proposal').textContent, /No rebalance was generated/);
  assert.match($('proposal').textContent, /After-rebalance drift Not available/);
  assert.equal($('report').hidden, false);
});

test('search, direction, pagination, empty state and holdings use displayed data', () => {
  const {data, dom, $} = setup(); mount(data);
  assert.equal($('company-count').textContent, '1–20 of 25');
  $('company-next').click();
  assert.equal($('company-count').textContent, '21–25 of 25');
  $('company-search').value = 'example';
  $('company-search').dispatchEvent(new dom.window.Event('input'));
  assert.equal($('company-count').textContent, '1–1 of 1');
  $('direction').value = 'over';
  $('direction').dispatchEvent(new dom.window.Event('change'));
  assert.match($('company-rows').textContent, /No matching entries/);
  assert.equal($('company-next').disabled, true);
  $('holding-search').value = 'Bond';
  $('holding-search').dispatchEvent(new dom.window.Event('input'));
  assert.match($('holding-rows').textContent, /BOND.*\$80.00.*8%/);
  assert.equal($('holding-count').textContent, '1–1 of 1');
});

test('labels remain text and unsupported proposal states fail closed', () => {
  const {data, $} = setup(); mount(data);
  assert.match($('holding-rows').textContent, /<img src=x/);
  assert.equal($('holding-rows').querySelector('img'), null);
  data.proposal.after = {};
  assert.throws(() => mount(data), /Unsupported proposal snapshot/);
});
