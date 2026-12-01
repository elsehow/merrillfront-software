import { useMemo } from 'preact/hooks';
import { Table } from './shared/Table.jsx';

const BASE_HEADERS = [
  { key: 'asset_class', label: 'Class' },
  { key: 'actual_pct', label: 'Actual', num: true, pct: true },
];

const PROJECTED_HEADER = { key: 'projected_pct', label: 'Projected', num: true, pct: true };
const TAIL_HEADERS = [
  { key: 'target_pct', label: 'Target', num: true, pct: true },
  { key: 'diff_pct', label: 'Drift', num: true, signed: true, pct: true },
];
const PROJECTED_DRIFT_HEADER = { key: 'projected_diff_pct', label: 'Proj. Drift', num: true, signed: true, pct: true };
const AFTER_REBAL_HEADERS = [
  { key: 'after_pct', label: 'After Rebal', num: true, pct: true },
  { key: 'after_diff_pct', label: 'Drift After', num: true, signed: true, pct: true },
];
const VALUE_HEADER = { key: 'actual_dollars', label: 'Value', num: true, dollar: true };

/**
 * @param {{
 *   rows: Array<Record<string, any>>,
 *   forecast?: { snapshots?: Array<Record<string, any>> } | null,
 *   postTradeAllocation?: Record<string, number> | null,
 * }} props
 */
export function AllocationTable({ rows, forecast, postTradeAllocation }) {
  const { headers, tableRows } = useMemo(() => {
    const snaps = forecast?.snapshots;
    const hasProjection = snaps && snaps.length > 1;
    const final = hasProjection ? snaps[snaps.length - 1] : null;

    const postTotal = postTradeAllocation
      ? Object.values(postTradeAllocation).reduce((s, v) => s + v, 0)
      : 0;
    const hasPostTrade = postTotal > 0;

    const hdrs = [
      ...BASE_HEADERS,
      ...(hasProjection ? [PROJECTED_HEADER] : []),
      ...TAIL_HEADERS,
      ...(hasPostTrade ? AFTER_REBAL_HEADERS : []),
      ...(hasProjection ? [PROJECTED_DRIFT_HEADER] : []),
      VALUE_HEADER,
    ];

    const data = (rows || []).map(r => {
      const row = { ...r };
      if (final) {
        row.projected_pct = final.allocations[r.asset_class] || 0;
        row.projected_diff_pct = row.projected_pct - r.target_pct;
      }
      if (hasPostTrade) {
        row.after_pct = (postTradeAllocation[r.asset_class] || 0) / postTotal;
        row.after_diff_pct = row.after_pct - r.target_pct;
      }
      return row;
    });

    return { headers: hdrs, tableRows: data };
  }, [rows, forecast, postTradeAllocation]);

  return <Table headers={headers} rows={tableRows} />;
}
