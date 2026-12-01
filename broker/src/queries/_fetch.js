// Throws on non-OK so useQuery surfaces it as isError/error rather than landing
// the server's error envelope in `data`. Server `{error: "..."}` envelopes are
// unwrapped into the thrown message.
/**
 * @template T
 * @param {string} url
 * @param {RequestInit} [options]
 * @returns {Promise<T>}
 */
export async function fetchJson(url, options) {
  const r = await fetch(url, options);
  if (!r.ok) {
    let msg = `${r.status} ${r.statusText}`;
    try {
      const body = await r.json();
      if (body?.error) msg = body.error;
    } catch {
      // body wasn't JSON or was empty — keep the status-based message
    }
    throw new Error(msg);
  }
  return r.json();
}
