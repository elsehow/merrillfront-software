// Geometry for the capital-gains budget gauge in the waterfall.
//
// This year's realized gains draw against a loss budget:
//   budget = freeRoom  (net losses already booked this year beyond the
//                       IRS $3k ordinary-income slice — room carried in)
//          + losses    (losses this plan harvests — room the plan creates)
// Gains inside the budget owe nothing; gains past it are taxed.
//
// Every segment is a width as a fraction [0, 1] of one track. The track
// is scaled to max(budget, gains), so a plan inside budget fills to at
// most the shaded area's edge and an over-budget plan spills past it.
//
// Layout (left → right):
//   room      [0, room)                       shaded: carried-in budget
//   harvested [room, room+harvested)          shaded (hatched): plan-created
//   used      [0, used)                       fill: gains inside budget
//   over      [room+harvested, …+over)        fill: gains past budget (taxed)

/**
 * @param {{ gains?: number|null, losses?: number|null, freeRoom?: number|null }} x
 * @returns {{ budget: number, scale: number, room: number, harvested: number,
 *             used: number, over: number }}
 */
export function gainsBudgetLayout({ gains, losses, freeRoom }) {
  const g = Math.max(0, gains ?? 0);
  const l = Math.max(0, losses ?? 0);
  const r = Math.max(0, freeRoom ?? 0);
  const budget = r + l;
  const scale = Math.max(budget, g);
  if (scale <= 0) {
    return { budget: 0, scale: 0, room: 0, harvested: 0, used: 0, over: 0 };
  }
  return {
    budget,
    scale,
    room: r / scale,
    harvested: l / scale,
    used: Math.min(g, budget) / scale,
    over: Math.max(0, g - budget) / scale,
  };
}
