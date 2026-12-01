/**
 * URL query helpers — single source of truth for reading `as_of`.
 *
 * `as_of` lets the user "step time" — see what the optimizer would say on a
 * different date, which matters for wash-sale aging and for lots crossing
 * the long-term boundary. Backend reads it from `request.args.get("as_of")`
 * on /api/optimizer; absent → server uses `clock.today()`.
 *
 * Read straight off `window.location`: the app is a single view with no
 * router, so there is no navigation to subscribe to.
 */

/**
 * Read `as_of` from the URL query string.
 *
 * @returns {string | null} ISO date (YYYY-MM-DD), or null when absent.
 */
export function useAsOf() {
  return new URLSearchParams(window.location.search).get('as_of') || null;
}
