# CLAUDE.md

Lean 4 proof that five unit squares need a square of side `2 + 1/√2`, and that
the optimal packing is unique, plus a web page that illustrates it. `Plan.md` has
the proof design and the map from the paper to Lean names.

## Commands

```bash
./scripts/setup.sh                              # install, fetch Mathlib cache, build
./scripts/check.sh                              # everything CI runs
cd lean && lake build                           # proofs
cd lean && lake build FiveSquares.Pair          # one file and what it needs
cd lean && lake env lean AxiomCheck.lean        # no sorry, no extra axioms
cd web && npm run dev                           # page with live reload
cd web && npm test && npm run build             # tests, type check, bundle
```

`lake` is in `~/.elan/bin`. Run it from `lean/`, not from the repository root.

## Layout

- `lean/FiveSquares/Defs.lean`: definitions. The meaning of every theorem depends on it.
- `lean/FiveSquares/`: `DistanceBound` → `Geometry` → `Pair` → `Main` → `Area`.
  `KeyInequality` depends only on `DistanceBound`, and nothing depends on it.
- `web/src/geometry.ts`: floating-point copy of the Lean definitions.
- `web/src/playground.ts`, `web/src/steps.ts`: the two halves of the page.

## Rules for the Lean code

- No `sorry`, `axiom` or `native_decide`. `AxiomCheck.lean` must pass. Add new
  headline theorems to it.
- Do not change `Defs.lean` or a headline statement to make a proof easier. If
  one has to change, say so explicitly.
- Import single Mathlib modules, never `import Mathlib`. Environments without the
  Mathlib cache compile every import from source. Keep measure theory in `Area.lean`.
- Work with `c`, `s` and `c ^ 2 + s ^ 2 = 1`, not with angles.
- `ℝ × ℝ` has the sup metric. Never use `dist` or `‖·‖` on `Plane` for a Euclidean
  length. Write `(z.1 - px) ^ 2 + (z.2 - py) ^ 2`.
- `K` is `2 + 1/√2`. Use `K_eq` for the form `2 + √2 * (1/2)`.

## Rules for the web code

- No runtime dependencies.
- If a definition changes in Lean, change `geometry.ts` to match, with a test.
- Coordinates are mathematical, y upwards. `svg.ts` does the flip.
- The page must not claim to prove anything itself.
- Step captions name Lean theorems. Update them when a theorem is renamed.

## Upgrading Lean

Set the same version in `lean/lean-toolchain` and in `rev` in `lean/lakefile.toml`,
then run `lake update` and `lake build` in `lean/`, and commit `lake-manifest.json`.
