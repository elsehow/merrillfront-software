import { useRef, useEffect, memo } from 'preact/compat';
import Plotly from 'plotly.js-basic-dist';

const DEFAULT_CONFIG = { responsive: true, displayModeBar: false };

/**
 * Plotly's strict trace types reject literal `type: 'scatter'` (it expects
 * narrowed string literals like `'scatter' as const`). Since callers
 * already shape their data correctly for the runtime, loosen the JSX-side
 * prop types to plain arrays/records. The strict types still apply inside
 * `src/lib/charts.js` factory functions where they actually catch typos.
 *
 * @typedef {{
 *   data: any[] | null,
 *   layout: Record<string, any> | null,
 *   config?: Record<string, any>,
 * }} PlotlyChartProps
 */

/** @param {PlotlyChartProps} props */
function PlotlyChartImpl({ data, layout, config = DEFAULT_CONFIG }) {
  const ref = useRef(null);

  useEffect(() => {
    if (!ref.current || !data) return;

    Plotly.newPlot(ref.current, data, layout, config);

    return () => {
      if (ref.current) Plotly.purge(ref.current);
    };
  }, [data, layout]);

  return <div ref={ref} class="chart-container" />;
}

/** @type {(props: PlotlyChartProps) => import('preact').VNode} */
export const PlotlyChart = memo(PlotlyChartImpl);
