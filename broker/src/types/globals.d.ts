// Type-only chart namespace for JSDoc. Runtime Plotly is imported locally.

import type * as PlotlyTypes from 'plotly.js-basic-dist';

declare global {
  // The `Plotly.Data`, `Plotly.Layout`, etc. type aliases used in JSDoc.
  // Declared inside `global` so they're accessible without import.
  // eslint-disable-next-line @typescript-eslint/no-namespace
  namespace Plotly {
    type Data = PlotlyTypes.Data;
    type Layout = PlotlyTypes.Layout;
    type Config = PlotlyTypes.Config;
  }
}

export {};
