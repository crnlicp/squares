/**
 * Floating-point counterparts of the definitions in lean/FiveSquares.
 * They drive the pictures. The proofs are the Lean files, not this module.
 */

export interface Point {
  x: number;
  y: number;
}

/** A closed unit square: `unitSquare cx cy θ` in Defs.lean. */
export interface Tile {
  cx: number;
  cy: number;
  /** Rotation in radians. */
  theta: number;
}

/** The optimal side, `K` in Defs.lean. */
export const K = 2 + Math.SQRT1_2;

/** Touching tiles must not count as overlapping because of rounding. */
export const EPS = 1e-9;

/** Horizontal and vertical extent of a tile, u = |cos θ| + |sin θ|. */
export const span = (theta: number): number =>
  Math.abs(Math.cos(theta)) + Math.abs(Math.sin(theta));

/** Corners in counter-clockwise order. */
export function vertices({ cx, cy, theta }: Tile): Point[] {
  const c = Math.cos(theta) / 2;
  const s = Math.sin(theta) / 2;
  return [
    { x: cx + c - s, y: cy + s + c },
    { x: cx - c - s, y: cy - s + c },
    { x: cx - c + s, y: cy - s - c },
    { x: cx + c + s, y: cy + s - c },
  ];
}

/** How far a tile sticks out of the board. Zero or less means it fits
 * (`tile_subset_board_iff` in Geometry.lean). */
export const overhang = (t: Tile, L: number): number =>
  Math.max(Math.abs(t.cx), Math.abs(t.cy)) - (L - span(t.theta)) / 2;

export const fits = (t: Tile, L: number): boolean => overhang(t, L) <= EPS;

/** Largest signed gap over the four side normals (separating axis test).
 * The interiors are disjoint exactly when it is non-negative. */
export function separation(a: Tile, b: Tile): number {
  const dx = b.cx - a.cx;
  const dy = b.cy - a.cy;
  // along a side normal of one tile the widths are 1 and W(θ - θ')
  const reach = (1 + span(a.theta - b.theta)) / 2;
  let best = -Infinity;
  for (const theta of [a.theta, b.theta]) {
    const c = Math.cos(theta);
    const s = Math.sin(theta);
    best = Math.max(best, Math.abs(c * dx + s * dy), Math.abs(c * dy - s * dx));
  }
  return best - reach;
}

export const overlap = (a: Tile, b: Tile): boolean => separation(a, b) < -EPS;

/** Whether a point is strictly inside a tile. */
export function strictlyInside(p: Point, t: Tile): boolean {
  const c = Math.cos(t.theta);
  const s = Math.sin(t.theta);
  const dx = p.x - t.cx;
  const dy = p.y - t.cy;
  return Math.max(Math.abs(c * dx + s * dy), Math.abs(c * dy - s * dx)) < 0.5 - EPS;
}

export interface Report {
  outside: number[];
  overlaps: [number, number][];
  valid: boolean;
}

/** Checks the two conditions of `IsPacking` that can fail for drawn tiles. */
export function checkPacking(tiles: Tile[], L: number): Report {
  const outside = tiles.flatMap((t, i) => (fits(t, L) ? [] : [i]));
  const overlaps: [number, number][] = [];
  for (let i = 0; i < tiles.length; i++)
    for (let j = i + 1; j < tiles.length; j++)
      if (overlap(tiles[i], tiles[j])) overlaps.push([i, j]);
  return { outside, overlaps, valid: outside.length === 0 && overlaps.length === 0 };
}

/** Two tiles whose centres share a closed quadrant. Five tiles always have such a
 * pair (`exists_pair` in Main.lean). */
export function sharedQuadrant(tiles: Tile[]): [number, number] | null {
  const seen = new Map<string, number>();
  for (let i = 0; i < tiles.length; i++) {
    const key = `${tiles[i].cx >= 0}${tiles[i].cy >= 0}`;
    const j = seen.get(key);
    if (j !== undefined) return [j, i];
    seen.set(key, i);
  }
  return null;
}

/** Göbel's packing spread over a board of side L ≥ K: diamond first, then corners. */
export function spreadPacking(L: number): Tile[] {
  const a = (L - 1) / 2;
  return [
    { cx: 0, cy: 0, theta: Math.PI / 4 },
    { cx: a, cy: a, theta: 0 },
    { cx: a, cy: -a, theta: 0 },
    { cx: -a, cy: a, theta: 0 },
    { cx: -a, cy: -a, theta: 0 },
  ];
}
