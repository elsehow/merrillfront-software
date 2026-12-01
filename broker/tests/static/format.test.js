import { describe, test, expect } from 'vitest';
import { fmt, fmtSigned, fmtPct, fmtPctSigned, signClass, fmtCompact, fmtCompactSigned } from '../../src/lib/format.js';

describe('fmt', () => {
    test('formats positive dollars', () => {
        expect(fmt(1234567)).toBe('$1,234,567');
    });
    test('formats negative as absolute value', () => {
        expect(fmt(-500)).toBe('$500');
    });
    test('rounds to integer', () => {
        expect(fmt(1234.7)).toBe('$1,235');
    });
    test('formats zero', () => {
        expect(fmt(0)).toBe('$0');
    });
});

describe('fmtSigned', () => {
    test('positive gets +', () => {
        expect(fmtSigned(500)).toBe('+$500');
    });
    test('negative gets -', () => {
        expect(fmtSigned(-200)).toBe('-$200');
    });
    test('zero gets +', () => {
        expect(fmtSigned(0)).toBe('+$0');
    });
});

describe('fmtPct', () => {
    test('converts decimal to percentage', () => {
        expect(fmtPct(0.543)).toBe('54.3%');
    });
    test('handles zero', () => {
        expect(fmtPct(0)).toBe('0.0%');
    });
    test('handles 1.0', () => {
        expect(fmtPct(1)).toBe('100.0%');
    });
});

describe('fmtPctSigned', () => {
    test('positive gets +', () => {
        expect(fmtPctSigned(0.05)).toBe('+5.0%');
    });
    test('negative keeps -', () => {
        expect(fmtPctSigned(-0.02)).toBe('-2.0%');
    });
    test('zero gets +', () => {
        expect(fmtPctSigned(0)).toBe('+0.0%');
    });
});

describe('signClass', () => {
    test('negative returns "negative"', () => {
        expect(signClass(-5)).toBe('negative');
    });
    test('positive returns "positive"', () => {
        expect(signClass(5)).toBe('positive');
    });
    test('zero returns empty', () => {
        expect(signClass(0)).toBe('');
    });
    test('null returns empty', () => {
        expect(signClass(null)).toBe('');
    });
});

describe('fmtCompact', () => {
    test('null returns dash', () => {
        expect(fmtCompact(null)).toBe('—');
        expect(fmtCompact(undefined)).toBe('—');
    });
    test('millions with 2 decimals under 10M', () => {
        expect(fmtCompact(1_234_567)).toBe('$1.23M');
    });
    test('millions with 1 decimal at 10M+', () => {
        expect(fmtCompact(12_345_678)).toBe('$12.3M');
    });
    test('thousands', () => {
        expect(fmtCompact(45_000)).toBe('$45K');
    });
    test('small numbers with commas', () => {
        expect(fmtCompact(900)).toBe('$900');
    });
    test('uses absolute value', () => {
        expect(fmtCompact(-5_000)).toBe('$5K');
    });
});

describe('fmtCompactSigned', () => {
    test('null returns dash', () => {
        expect(fmtCompactSigned(null)).toBe('—');
    });
    test('positive millions', () => {
        expect(fmtCompactSigned(1_500_000)).toBe('+$1.5M');
    });
    test('negative thousands', () => {
        expect(fmtCompactSigned(-45_000)).toBe('-$45K');
    });
    test('positive small', () => {
        expect(fmtCompactSigned(500)).toBe('+$500');
    });
    test('negative small', () => {
        expect(fmtCompactSigned(-50)).toBe('-$50');
    });
});
