import { describe, test, expect } from 'vitest';
import { bandTrace, lineTrace } from '../../src/lib/charts.js';

describe('bandTrace', () => {
  const years = [2026, 2027, 2028];
  const lower = [100, 110, 120];
  const upper = [200, 220, 240];

  test('returns exactly two traces (baseline + fill)', () => {
    const out = bandTrace({ years, lower, upper, color: '#ff0000', opacity: 0.2, name: 'test' });
    expect(out).toHaveLength(2);
  });

  test('first trace is the invisible baseline at the lower edge', () => {
    const [baseline] = bandTrace({ years, lower, upper, color: '#ff0000', opacity: 0.2, name: 'test' });
    expect(baseline.x).toEqual(years);
    expect(baseline.y).toEqual(lower);
    expect(baseline.line.width).toBe(0);
    expect(baseline.showlegend).toBe(false);
    expect(baseline.hoverinfo).toBe('skip');
    expect(baseline.fill).toBeUndefined(); // baseline doesn't fill
  });

  test('second trace fills upward to the upper edge', () => {
    const [, fill] = bandTrace({ years, lower, upper, color: '#ff0000', opacity: 0.2, name: 'p10–p90' });
    expect(fill.x).toEqual(years);
    expect(fill.y).toEqual(upper);
    expect(fill.fill).toBe('tonexty');
    expect(fill.name).toBe('p10–p90');
    expect(fill.line.width).toBe(0);
  });

  test('fill color uses hex+alpha derived from the input color and opacity', () => {
    const [, fill] = bandTrace({ years, lower, upper, color: '#ff0000', opacity: 0.5, name: 'x' });
    // hexToRgba('#ff0000', 0.5) = 'rgba(255,0,0,0.5)'
    expect(fill.fillcolor).toBe('rgba(255,0,0,0.5)');
  });

  test('showlegend defaults to true on the fill trace', () => {
    const [, fill] = bandTrace({ years, lower, upper, color: '#ff0000', opacity: 0.2, name: 'x' });
    expect(fill.showlegend).toBe(true);
  });

  test('showlegend=false hides the fill from the legend', () => {
    const [, fill] = bandTrace({ years, lower, upper, color: '#ff0000', opacity: 0.2, name: 'x', showlegend: false });
    expect(fill.showlegend).toBe(false);
  });

  test('two consecutive bands stack via tonexty (lower of band N == upper of band N-1)', () => {
    // Composing two bands: p10-p25 then p25-p50.
    // The second baseline must equal the first's upper edge so tonexty draws above it.
    const a = bandTrace({ years, lower, upper, color: '#000', opacity: 0.1, name: 'p10–p25' });
    const b = bandTrace({ years, lower: upper, upper: [300, 320, 340], color: '#000', opacity: 0.2, name: 'p25–p50' });
    expect(b[0].y).toEqual(a[1].y);
  });
});

describe('lineTrace', () => {
  const years = [2026, 2027];
  const values = [50, 60];

  test('returns a single trace with width-2 line in the given color', () => {
    const trace = lineTrace({ years, values, color: '#abc', name: 'Median', hovertemplate: 'x' });
    expect(trace.type).toBe('scatter');
    expect(trace.mode).toBe('lines');
    expect(trace.line.color).toBe('#abc');
    expect(trace.line.width).toBe(2);
    expect(trace.x).toEqual(years);
    expect(trace.y).toEqual(values);
    expect(trace.name).toBe('Median');
  });

  test('passes through hovertemplate verbatim', () => {
    const tmpl = '%{x}<br>v: $%{y}';
    const trace = lineTrace({ years, values, color: '#abc', name: 'X', hovertemplate: tmpl });
    expect(trace.hovertemplate).toBe(tmpl);
  });

  test('extra Plotly props (dash, yaxis) merge into the trace', () => {
    const trace = lineTrace({
      years, values, color: '#abc', name: 'Glide', hovertemplate: 'x',
      yaxis: 'y2', dash: 'dot',
    });
    expect(trace.yaxis).toBe('y2');
    expect(trace.dash).toBe('dot');
  });
});
