import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Definitions

The statements in `FiveSquares.Main` depend only on this file and Mathlib, so
this is the file to read when checking that the theorems say what they should.

* `unitSquare cx cy θ` is the closed unit square with centre `(cx, cy)` turned by `θ`.
* `board L` is the container `[-L/2, L/2]²`.
* `IsPacking L M`: the sets `M i` are unit squares in `board L` whose
  (topological) interiors are pairwise disjoint.
* `optimalPacking` is Göbel's arrangement: a central diamond and four corner tiles.
-/

open Set Real

namespace FiveSquares

/-- The plane. The topology is the usual one, and lengths are always written
out in coordinates, so the sup metric on `ℝ × ℝ` never enters a statement. -/
abbrev Plane := ℝ × ℝ

/-- The square with centre `(cx, cy)`, side `1`, and side directions `(c, s)` and
`(-s, c)`. It is a unit square when `c ^ 2 + s ^ 2 = 1`. A point belongs to
it when its two coordinates in the turned frame have absolute value at most `1/2`. -/
def tile (cx cy c s : ℝ) : Set Plane :=
  {p | |c * (p.1 - cx) + s * (p.2 - cy)| ≤ 1 / 2 ∧
       |-s * (p.1 - cx) + c * (p.2 - cy)| ≤ 1 / 2}

/-- The closed unit square with centre `(cx, cy)`, rotated by the angle `θ`. -/
noncomputable def unitSquare (cx cy θ : ℝ) : Set Plane := tile cx cy (cos θ) (sin θ)

/-- A set is a unit square if it is one in some position and orientation. -/
def IsUnitSquare (S : Set Plane) : Prop := ∃ cx cy θ : ℝ, S = unitSquare cx cy θ

/-- The container `[-L/2, L/2]²`. -/
def board (L : ℝ) : Set Plane := {p | |p.1| ≤ L / 2 ∧ |p.2| ≤ L / 2}

/-- The closed disk of radius `r` centred at the origin. -/
def disk (r : ℝ) : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}

/-- `M` is a packing of `n` unit squares in the square of side `L`. -/
structure IsPacking {n : ℕ} (L : ℝ) (M : Fin n → Set Plane) : Prop where
  isUnitSquare : ∀ i, IsUnitSquare (M i)
  subset_board : ∀ i, M i ⊆ board L
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (M i)) (interior (M j))

/-- The optimal side `K = 2 + 1/√2`. -/
noncomputable def K : ℝ := 2 + 1 / √2

/-- The sign `+1` or `-1` attached to a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The axis-parallel unit tile in the corner `(sgn e₁, sgn e₂)` of `board L`. -/
def cornerTile (L : ℝ) (e : Bool × Bool) : Set Plane :=
  {p | L / 2 - 1 ≤ sgn e.1 * p.1 ∧ sgn e.1 * p.1 ≤ L / 2 ∧
       L / 2 - 1 ≤ sgn e.2 * p.2 ∧ sgn e.2 * p.2 ≤ L / 2}

/-- The central diamond `|x| + |y| ≤ 1/√2`: the unit square turned by 45°. -/
def diamond : Set Plane := {p | |p.1| + |p.2| ≤ 1 / √2}

/-- Göbel's packing: tile `0` is the diamond, tiles `1` to `4` are the corner tiles. -/
noncomputable def optimalPacking : Fin 5 → Set Plane :=
  ![diamond, cornerTile K (true, true), cornerTile K (true, false),
    cornerTile K (false, true), cornerTile K (false, false)]

end FiveSquares
