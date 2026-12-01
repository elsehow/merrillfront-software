/**
 * Plotly chart primitives — pure factories for the trace and layout shapes
 * we reach for repeatedly. Keeps numeric/structural concerns out of the
 * theme-coupled rendering bits.
 *
 * Types come from `Plotly` (declared as a global in src/types/globals.d.ts,
 * backed by @types/plotly.js-basic-dist). Factory return types use
 * `Plotly.Data` / `Partial<Plotly.Layout>` so callers get IDE hints and
 * `tsc --checkJs` catches typos in trace keys.
 */

import { hexToRgba } from './theme.js';

/**
 * Solid bar trace. Used for histogram-shaped data where each bar's color may
 * differ (signed-distribution charts, tax-alpha waterfall, etc.). Set
 * `orientation: 'h'` and provide `base` for horizontal Gantt-style bars.
 *
 * @param {{ x: (number|null)[], y: (number|string|null)[], color?: string | string[],
 *           borderColor?: string | string[], hovertemplate?: string,
 *           name?: string, showlegend?: boolean,
 *           orientation?: 'h'|'v', base?: number[] }} args
 * @returns {Plotly.Data}
 */
export function barTrace({
  x, y, color, borderColor, hovertemplate, name,
  showlegend = false, orientation, base,
}) {
  /** @type {any} */
  const marker = { color };
  if (borderColor) {
    marker.line = { color: borderColor, width: 0.5 };
  } else if (orientation) {
    marker.line = { width: 0 };
  }
  /** @type {any} */
  const trace = {
    x, y,
    type: 'bar',
    marker,
    hovertemplate,
    name,
    showlegend,
  };
  if (orientation) trace.orientation = orientation;
  if (base !== undefined) trace.base = base;
  return trace;
}

/**
 * Filled-area trace with a visible top line. Use `fill: 'tozeroy'` for the
 * bottom of a stacked area, then `fill: 'tonexty'` for stacked layers on top.
 * `hoverinfo: 'skip'` is set so that a separate `hoverMarkerTrace` controls
 * the tooltip (Plotly's default fill hover is messy for stacked areas).
 *
 * @param {{ x: (number|string)[], y: number[], color: string,
 *           fill?: 'tozeroy'|'tonexty', opacity?: number, lineWidth?: number,
 *           name?: string, showlegend?: boolean }} args
 * @returns {Plotly.Data}
 */
export function areaTrace({
  x, y, color, fill = 'tonexty', opacity = 0.18, lineWidth = 1.5,
  name, showlegend = true,
}) {
  return {
    x, y,
    mode: 'lines',
    type: 'scatter',
    fill,
    fillcolor: hexToRgba(color, opacity),
    line: { color, width: lineWidth },
    name,
    showlegend,
    hoverinfo: 'skip',
  };
}

/**
 * Invisible marker trace used as a hover surface over composite charts. The
 * markers render with zero opacity; the `text` array drives `hovertemplate`
 * so a single tooltip describes all overlaid traces at the hovered x.
 *
 * @param {{ x: (number|string)[], y: number[], text: string[],
 *           hovertemplate?: string }} args
 * @returns {Plotly.Data}
 */
export function hoverMarkerTrace({ x, y, text, hovertemplate = '%{text}<extra></extra>' }) {
  return {
    x, y,
    mode: 'markers',
    type: 'scatter',
    marker: { size: 8, color: 'rgba(0,0,0,0)' },
    showlegend: false,
    name: '',
    text,
    hovertemplate,
  };
}

/**
 * One percentile band (e.g. p25–p50). Returns TWO traces:
 *   1. invisible baseline at `lower` so the next trace's `tonexty` fill
 *      paints between lower and upper
 *   2. fill trace at `upper` with `fill: 'tonexty'`
 *
 * To stack bands, set the next band's `lower` equal to the previous band's
 * `upper` so the fills compose correctly (the test enforces this contract).
 *
 * @param {{
 *   years: (number|string)[],
 *   lower: number[],
 *   upper: number[],
 *   color: string,
 *   opacity: number,
 *   name: string,
 *   showlegend?: boolean,
 *   yaxis?: string,
 * }} args
 */
export function bandTrace({ years, lower, upper, color, opacity, name, showlegend = true, yaxis }) {
  const axis = yaxis ? { yaxis } : {};
  return [
    {
      x: years, y: lower,
      mode: 'lines', line: { width: 0 },
      showlegend: false, hoverinfo: 'skip',
      type: 'scatter',
      ...axis,
    },
    {
      x: years, y: upper,
      mode: 'lines', line: { width: 0 },
      fill: 'tonexty', fillcolor: hexToRgba(color, opacity),
      name,
      hoverinfo: 'skip', showlegend,
      type: 'scatter',
      ...axis,
    },
  ];
}

/**
 * Solid line trace. Defaults to width 2 and the given color. Any extra props
 * spread onto the trace (e.g. `yaxis: 'y2'`, `dash: 'dot'`).
 */
export function lineTrace({ years, values, color, name, hovertemplate, ...overrides }) {
  return {
    x: years, y: values,
    mode: 'lines',
    line: { color, width: 2 },
    name,
    hovertemplate,
    type: 'scatter',
    ...overrides,
  };
}

/**
 * Build a Plotly layout pre-populated with our app defaults (margins, fonts,
 * monospace axis ticks, transparent background, dollar/year tick formats).
 * Pass `themeLayout` and `themeAxis` from `useThemeColors()`. Any keys passed
 * in `overrides` win — typical override is `margin`, `height`, `yaxis2`, or
 * `legend.y`.
 */
export function chartLayout({ themeLayout, themeAxis, C, title, height = 280, ...overrides }) {
  const dimFont = { color: C.fgDim, size: 11, family: "'DM Mono', monospace" };
  const axisTitleFont = { color: C.fgDim, size: 10, family: "'DM Mono', monospace" };
  const legendFont = { color: C.fgMuted, size: 10, family: "'DM Mono', monospace" };

  const base = {
    ...themeLayout,
    margin: { l: 60, r: 20, t: 36, b: 44 },
    height,
    xaxis: { ...themeAxis, dtick: 5 },
    yaxis: { ...themeAxis, tickprefix: '$', tickformat: ',.0f' },
    legend: {
      font: legendFont,
      bgcolor: 'rgba(0,0,0,0)',
      orientation: 'h', y: -0.15, x: 0,
    },
  };

  if (title) {
    base.title = { text: title, font: dimFont, x: 0, xanchor: 'left' };
  }

  // Shallow-merge so callers can override leaves like xaxis/yaxis/legend cleanly.
  const merged = { ...base, ...overrides };
  if (overrides.xaxis) {
    merged.xaxis = { ...base.xaxis, ...overrides.xaxis };
    if (overrides.xaxis.title) {
      merged.xaxis.title = typeof overrides.xaxis.title === 'string'
        ? { text: overrides.xaxis.title, font: axisTitleFont }
        : overrides.xaxis.title;
    }
  }
  if (overrides.yaxis) {
    merged.yaxis = { ...base.yaxis, ...overrides.yaxis };
    if (overrides.yaxis.title) {
      merged.yaxis.title = typeof overrides.yaxis.title === 'string'
        ? { text: overrides.yaxis.title, font: axisTitleFont }
        : overrides.yaxis.title;
    }
  }
  if (overrides.legend) {
    merged.legend = { ...base.legend, ...overrides.legend };
  }
  return merged;
}
