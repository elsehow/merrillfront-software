import { describe, test, expect } from 'vitest';
import { gainsBudgetLayout } from '../../src/lib/gainsBudget.js';

const close = (a, b) => Math.abs(a - b) < 1e-9;

describe('gainsBudgetLayout', () => {
  test('plan sized to the budget: shading and fill both reach the edge', () => {
    // Invented exact budget: 800 gains = 600 room + 200 harvested.
    const L = gainsBudgetLayout({ gains: 800, losses: 200, freeRoom: 600 });
    expect(L.budget).toBe(800);
    expect(L.scale).toBe(800);
    expect(close(L.room + L.harvested, 1)).toBe(true);
    expect(close(L.used, 1)).toBe(true);
    expect(L.over).toBe(0);
  });

  test('inside budget: fill stops short of the shaded edge', () => {
    const L = gainsBudgetLayout({ gains: 10000, losses: 2000, freeRoom: 30000 });
    expect(L.scale).toBe(32000);
    expect(close(L.room, 30000 / 32000)).toBe(true);
    expect(close(L.harvested, 2000 / 32000)).toBe(true);
    expect(close(L.used, 10000 / 32000)).toBe(true);
    expect(L.over).toBe(0);
  });

  test('over budget: track scales to gains, overflow starts where budget ends', () => {
    const L = gainsBudgetLayout({ gains: 40000, losses: 1000, freeRoom: 29000 });
    expect(L.budget).toBe(30000);
    expect(L.scale).toBe(40000);
    expect(close(L.room + L.harvested, 0.75)).toBe(true);
    expect(close(L.used, 0.75)).toBe(true);
    expect(close(L.over, 0.25)).toBe(true);
    expect(close(L.used + L.over, 1)).toBe(true);
  });

  test('no budget at all: every gain dollar is overflow', () => {
    const L = gainsBudgetLayout({ gains: 5000, losses: 0, freeRoom: 0 });
    expect(L.room).toBe(0);
    expect(L.harvested).toBe(0);
    expect(L.used).toBe(0);
    expect(L.over).toBe(1);
  });

  test('pure loss harvest: budget shaded, nothing used', () => {
    const L = gainsBudgetLayout({ gains: 0, losses: 8000, freeRoom: 0 });
    expect(L.scale).toBe(8000);
    expect(L.harvested).toBe(1);
    expect(L.room).toBe(0);
    expect(L.used).toBe(0);
    expect(L.over).toBe(0);
  });

  test('nothing at all: empty track, no division by zero', () => {
    const L = gainsBudgetLayout({ gains: 0, losses: 0, freeRoom: 0 });
    expect(L).toEqual({ budget: 0, scale: 0, room: 0, harvested: 0, used: 0, over: 0 });
  });

  test('null and negative inputs clamp to zero', () => {
    const L = gainsBudgetLayout({ gains: null, losses: -50, freeRoom: undefined });
    expect(L.scale).toBe(0);
    const M = gainsBudgetLayout({ gains: -100, losses: 0, freeRoom: 1000 });
    expect(M.used).toBe(0);
    expect(M.room).toBe(1);
  });
});
