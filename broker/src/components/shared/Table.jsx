import { fmt, fmtSigned, fmtPct, fmtPctSigned, signClass } from '../../lib/format.js';

// Header flags drive cell rendering: num right-aligns, signed adds +/-
// coloring, pct/dollar apply formatters, fmt(val, row) overrides everything.
/**
 * @typedef {{
 *   key: string, label: string,
 *   num?: boolean, signed?: boolean, pct?: boolean, dollar?: boolean,
 *   fmt?: (val: any, row: Record<string, any>) => any,
 *   cls?: string,
 * }} TableHeader
 *
 * @param {{
 *   headers: TableHeader[],
 *   rows: Array<Record<string, any>> | null | undefined,
 * }} props
 */
export function Table({ headers, rows }) {
  if (!rows || !rows.length) {
    return <p class="empty">No data.</p>;
  }

  return (
    <div class="table-wrap">
      <table>
        <thead>
          <tr>
            {headers.map(h => (
              <th key={h.key} class={h.num ? 'num' : undefined}>{h.label}</th>
            ))}
          </tr>
        </thead>
        <tbody>
          {rows.map((row, i) => (
            <tr key={i}>
              {headers.map(h => {
                const val = row[h.key];
                const classes = [];
                if (h.num) classes.push('num');
                if (h.signed && typeof val === 'number') classes.push(signClass(val));
                if (h.cls) classes.push(h.cls);

                let display;
                if (h.fmt) {
                  display = h.fmt(val, row);
                } else if (h.signed && typeof val === 'number') {
                  display = h.pct ? fmtPctSigned(val) : fmtSigned(val);
                } else if (h.pct && typeof val === 'number') {
                  display = fmtPct(val);
                } else if (h.dollar && typeof val === 'number') {
                  display = fmt(val);
                } else {
                  display = val ?? '\u2014';
                }

                return <td key={h.key} class={classes.join(' ') || undefined}>{display}</td>;
              })}
            </tr>
          ))}
        </tbody>
      </table>
    </div>
  );
}
