# Five squares

A Lean 4 proof, with an interactive web page, of this theorem:

> Five unit squares with disjoint interiors fit in a square of side `L` only if
> `L ≥ 2 + 1/√2`. At equality the packing is unique up to relabelling: four
> axis-parallel tiles in the corners and one tile in the centre, turned by 45°.

- `lean/` holds the proof, built on Mathlib.
- `web/` holds the page: movable tiles, and the four steps of the argument.
  It is published at <https://crnlicp.github.io/squares/> on every push to `main`.
- [Plan.md](Plan.md) explains the proof design and maps the sources to Lean names.

## Setup

You need git, curl and Node 22 (at least 20.19). This installs Lean if it is
missing, downloads the compiled Mathlib and builds the proofs:

```bash
./scripts/setup.sh
```

The Lean version is pinned in `lean/lean-toolchain` and Mathlib in
`lean/lakefile.toml`. Allow several gigabytes of disk space.

Open the page at the address this prints:

```bash
npm --prefix web run dev
```

Run every check that CI runs:

```bash
./scripts/check.sh
```

To read the proofs in an editor, open the `lean/` folder in VS Code with the
Lean 4 extension.

### Networks that block the Mathlib cache

`setup.sh` then compiles the needed part of Mathlib from source. That is about
2,350 of its 8,800 files and takes far longer than the download. The hosts to
allow are `release.lean-lang.org` for Lean, and `mathlib4.lean-cache.cloud` and
`lakecache.blob.core.windows.net` for the cache.

## The theorems

All in namespace `FiveSquares`. The definitions they rest on are in
`lean/FiveSquares/Defs.lean`.

```lean
theorem optimalPacking_isPacking : IsPacking K optimalPacking

theorem five_squares_optimal {L : ℝ} {M : Fin 5 → Set Plane} (h : IsPacking L M) :
    2 + 1 / √2 ≤ L

theorem isLeast_side_five :
    IsLeast {L : ℝ | ∃ M : Fin 5 → Set Plane, IsPacking L M} (2 + 1 / √2)

theorem five_squares_unique {M : Fin 5 → Set Plane} (h : IsPacking (2 + 1 / √2) M) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ k, M k = optimalPacking (σ k)
```

`lean/AxiomCheck.lean` fails to compile if any of them uses `sorry` or an axiom
beyond Lean's standard three.

## Sources

- F. Göbel, *Geometrical packing and covering problems*, 1979: the packing and its optimality.
- M. Karimi, *Optimality and Uniqueness of the Five-Square Packing via a Central
  Disk and a Quadrant Pigeonhole*, preprint, 2026: uniqueness.
- *Why five squares have only one optimal packing*, The Squares Project, issue
  1440: the shorter argument that the Lean proof follows.
