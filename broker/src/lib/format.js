const _usd = new Intl.NumberFormat('en-US', { maximumFractionDigits: 0 });

export function fmt(n) {
    return n == null || !Number.isFinite(n) ? '—' : '$' + _usd.format(Math.abs(n));
}

export function fmtSigned(n) {
    return n == null || !Number.isFinite(n) ? '—' : (n < 0 ? '-' : '+') + fmt(n);
}

export function fmtCad(n) {
    return n == null || !Number.isFinite(n) ? '—' : (n < 0 ? '-' : '') + 'C' + fmt(n);
}

export function fmtPct(n) {
    return (n * 100).toFixed(1) + '%';
}

export function fmtPctSigned(n) {
    return (n >= 0 ? '+' : '') + (n * 100).toFixed(1) + '%';
}

export function signClass(n) {
    if (n == null) return '';
    return n < 0 ? 'negative' : n > 0 ? 'positive' : '';
}

export function fmtCompact(n) {
    if (n == null) return '—';
    const abs = Math.abs(n);
    if (abs >= 1e6) return `$${(abs / 1e6).toFixed(abs >= 1e7 ? 1 : 2)}M`;
    if (abs >= 1e3) return `$${(abs / 1e3).toFixed(0)}K`;
    return `$${Math.round(abs).toLocaleString()}`;
}

export function fmtCompactSigned(n) {
    if (n == null) return '—';
    const sign = n >= 0 ? '+' : '-';
    const abs = Math.abs(n);
    if (abs >= 1e6) return `${sign}$${(abs / 1e6).toFixed(1)}M`;
    if (abs >= 1e3) return `${sign}$${(abs / 1e3).toFixed(0)}K`;
    return `${sign}$${abs.toFixed(0)}`;
}
