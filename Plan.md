# Plan

## Goal

Prove in Lean 4 that `s(5) = 2 + 1/√2` and that the optimal packing is unique,
with nothing assumed, and provide a page that makes the argument visible.

## Which proof to formalize

There are two sources, and they prove the main theorem differently.

| | Paper (Karimi) | Note (issue 1440) |
|---|---|---|
| Central tool | separating directions and a trigonometric inequality | a square of side `1/u` inside each tile |
| Hard step | concavity in an angle, three endpoint cases | `u + 1/u ≥ 2` |
| Two tiles | separating axis theorem | disk of radius ½ inside one of them |
| Disk radius | `0 < r < 4 - 2√2` | every `r > 0` |

The Lean proof follows the note. It needs no calculus, no angle normalization
and no separation theorem, and it proves more. The paper's statements of
Theorem 2, Lemma 6 and Theorem 7 are still what is proved. Proposition 4 is
proved separately, also for every `r > 0`.

## Design decisions

1. **Tiles are sets.** `IsPacking` speaks about subsets of the plane and their
   topological interiors, so the theorem says what a reader expects. Centre and
   angle appear only through `IsUnitSquare`.
2. **A tile is described by `(c, s)` with `c² + s² = 1`.** The angle appears in
   `unitSquare` and nowhere in the argument. Goals stay polynomial, within reach
   of `nlinarith`.
3. **The plane is `ℝ × ℝ`.** Its topology is the usual one. Its metric is the
   sup metric, so Euclidean lengths are written out in coordinates.
4. **No "without loss of generality" by reflection.** The quadrant is a pair of
   Booleans with a sign function `sgn`, and the pair lemma is stated for all
   four quadrants at once.
5. **Narrow imports.** No `import Mathlib`, so building from source is feasible.
   Measure theory is used only in `Area.lean`, not by the main theorem.

## From the sources to Lean

| Source | Lean | File |
|---|---|---|
| Unit square, board, packing, `K` | `IsUnitSquare`, `board`, `IsPacking`, `K` | `Defs` |
| Note §1, distance bound | `distance_bound`, `side_bound` | `DistanceBound` |
| Paper (2), containment | `tile_subset_board_iff` | `Geometry` |
| Paper Thm 2 and note §2, central disk | `central_disk`, `central_disk_sharp` | `Area` |
| Paper Prop. 4, key inequality | `key_inequality` | `KeyInequality` |
| Paper Lemma 6 and note §3, pair | `pair_bound` | `Pair` |
| Paper Thm 7 (i), the packing exists | `optimalPacking_isPacking` | `Main` |
| Paper Thm 7 (ii), optimality | `five_squares_optimal`, `isLeast_side_five` | `Main` |
| Paper Thm 7 (iii), uniqueness | `five_squares_unique`, `five_squares_unique_range` | `Main` |

**Not formalized:** Lemma 1 (b, c), Lemma 3 (separating direction) and Lemma 5
(separating axis theorem). They are internal steps of the paper's route that the
note's argument replaces.

## The proof in Lean

1. **Distance.** `exists_near` picks the point of the inscribed square closest
   to `P`. If all points of a tile are at distance at least `r` from `P`, then
   `side_bound` gives `L ≥ 2 + √2 r`, and at equality `u = 1` and both
   coordinate differences are `(L - 1)/2`.
2. **Disjoint interiors to distance.** An open set that meets a tile meets its
   interior (`inter_interior_nonempty`). So a tile disjoint from `T` keeps
   distance ½ from the centre of `T` (`far_of_disjoint`). A tile that shares no
   area with a disk of radius `r` keeps distance `r` from its centre.
3. **Pair.** Step 1 with `r = ½` gives `K ≤ L`. At equality a vertex of `S` lies
   at `P + (±q/2, ±q/2)` with `q = 1/√2`. It is not interior to `T`, which forces
   `c² = s² = ½`. Then `P` has less room than `S`'s centre, so `P = 0`.
4. **Five tiles.** The pigeonhole principle on the signs of the centres gives a
   pair. At equality one tile is the diamond, the others are corner tiles by
   step 1, and disjoint interiors make the assignment injective, so it is a
   permutation.

## A remark on the paper

The paper leaves open whether its cutoff `r < 4 - 2√2` can be removed. The note
removes it from Theorem 2. `key_inequality` removes it from Proposition 4 too.
With `t = cos ω + sin ω` the inscribed square gives `W(ω - θ) ≥ t/u`, and `t ≤ √2`
gives `2r ≥ √2 r t`. Adding them and using `u + 1/u ≥ 2` finishes the proof.

## Web page

Vite and TypeScript, with no runtime dependencies.

- `geometry.ts` repeats the Lean definitions in floating point: span,
  containment, separating axis test, shared quadrant. It is covered by tests.
- `playground.ts` is the board with five movable tiles (pointer and keyboard), a
  slider for `L`, and a live verdict.
- `steps.ts` draws the four steps, each naming the Lean theorem behind it.

The page illustrates and does not prove. Its overlap test has a tolerance of
`1e-9`, so that touching tiles count as disjoint.

## Status

- [x] Lean project, pinned toolchain and Mathlib
- [ ] Definitions, main theorem, central disk theorem, Proposition 4 (written, not yet compiled)
- [ ] Axiom check (written, not yet run)
- [x] Web page and tests
- [x] Setup and check scripts, CI workflow

## Possible next steps

- Formalize Lemmas 3 and 5, which would also cover the paper's own route.
- Restate the theorem for a container in any position and orientation.
- Publish the page with GitHub Pages.
