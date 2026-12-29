import { describe, expect, it } from "vitest";
import {
  checkPacking, fits, K, overlap, separation, sharedQuadrant, span, spreadPacking,
  strictlyInside, vertices, type Tile,
} from "./geometry";

const at = (cx: number, cy: number, theta = 0): Tile => ({ cx, cy, theta });

describe("single tiles", () => {
  it("has span 1 when axis-parallel and √2 at 45°", () => {
    expect(span(0)).toBeCloseTo(1);
    expect(span(Math.PI / 4)).toBeCloseTo(Math.SQRT2);
  });

  it("agrees with the vertices about containment", () => {
    for (let k = 0; k < 500; k++) {
      const t = at(Math.sin(k) * 1.2, Math.cos(3 * k) * 1.2, k * 0.37);
      const inside = vertices(t).every((v) => Math.abs(v.x) <= 1.5 && Math.abs(v.y) <= 1.5);
      expect(fits(t, 3)).toBe(inside);
    }
  });
});

describe("separation", () => {
  it("treats touching tiles as disjoint", () => {
    expect(separation(at(0, 0), at(1, 0))).toBeCloseTo(0);
    expect(overlap(at(0, 0), at(1, 0))).toBe(false);
    expect(overlap(at(0, 0), at(0.99, 0))).toBe(true);
  });

  it("agrees with a sampled overlap test", () => {
    for (let k = 0; k < 300; k++) {
      const a = at(0, 0, k * 0.61);
      const b = at(1.6 * Math.sin(k * 1.3), 1.6 * Math.cos(k * 2.1), k * 0.23);
      if (Math.abs(separation(a, b)) < 0.03) continue; // finer than the sampling grid
      let hit = false;
      for (let i = 0; i <= 100 && !hit; i++)
        for (let j = 0; j <= 100 && !hit; j++) {
          const p = i / 100 - 0.5;
          const q = j / 100 - 0.5;
          const x = p * Math.cos(a.theta) - q * Math.sin(a.theta);
          const y = p * Math.sin(a.theta) + q * Math.cos(a.theta);
          hit = strictlyInside({ x, y }, b);
        }
      expect(overlap(a, b)).toBe(hit);
    }
  });
});

describe("five tiles", () => {
  it("accepts the optimal packing at K and rejects it just below", () => {
    expect(checkPacking(spreadPacking(K), K).valid).toBe(true);
    expect(checkPacking(spreadPacking(K - 1e-6), K - 1e-6).valid).toBe(false);
  });

  it("always finds two centres in a common quadrant", () => {
    for (let k = 0; k < 200; k++) {
      const tiles = Array.from({ length: 5 }, (_, i) =>
        at(Math.sin(k * 5 + i * 2.3), Math.cos(k * 3 + i * 1.7)));
      const pair = sharedQuadrant(tiles);
      expect(pair).not.toBeNull();
      const [i, j] = pair!;
      expect(tiles[i].cx >= 0).toBe(tiles[j].cx >= 0);
      expect(tiles[i].cy >= 0).toBe(tiles[j].cy >= 0);
    }
  });
});
