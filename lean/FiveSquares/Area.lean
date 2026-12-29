import FiveSquares.Pair
import FiveSquares.Main
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The central disk theorem in terms of area (paper, Theorem 2)

The paper assumes `area (S ∩ D_r) = 0` and `0 < r < 4 - 2√2`. Here `volume` is Lebesgue
measure on the plane and `r > 0` is arbitrary, as in the note.
-/

open Set Real MeasureTheory

namespace FiveSquares

/-- A unit square that meets the disk in a null set stays at distance `r` from the centre. -/
lemma far_of_volume_eq_zero {r : ℝ} {S : Set Plane} (hS : IsUnitSquare S)
    (h : volume (S ∩ disk r) = 0) : ∀ z ∈ S, r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
  obtain ⟨cx, cy, θ, rfl⟩ := hS
  intro z hz
  by_contra hc
  have hU : IsOpen {p : Plane | p.1 ^ 2 + p.2 ^ 2 < r ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hne := inter_interior_nonempty hU hz (not_le.mp hc)
  have hpos := (hU.inter isOpen_interior).measure_pos volume hne
  refine hpos.ne' (measure_mono_null ?_ h)
  rintro p ⟨hp1, hp2⟩
  have hp : p.1 ^ 2 + p.2 ^ 2 < r ^ 2 := hp1
  exact ⟨interior_subset hp2, hp.le⟩

/-- **Theorem 2**, for every `r > 0`. A unit square in `board L` that shares no area with
the central disk of radius `r` forces `L ≥ 2 + √2 r`. At equality it is a corner tile. -/
theorem central_disk {L r : ℝ} {S : Set Plane} (hS : IsUnitSquare S) (hL : S ⊆ board L)
    (hr : 0 < r) (h : volume (S ∩ disk r) = 0) :
    2 + √2 * r ≤ L ∧ (L = 2 + √2 * r → ∃ e, S = cornerTile L e) :=
  disk_bound_of_far hS hL hr (far_of_volume_eq_zero hS h)

/-- The bound is attained: in the board of side `2 + √2 r` each corner tile meets the
disk only in one point. -/
theorem central_disk_sharp {r : ℝ} (hr : 0 < r) (e : Bool × Bool) :
    IsUnitSquare (cornerTile (2 + √2 * r) e) ∧
      cornerTile (2 + √2 * r) e ⊆ board (2 + √2 * r) ∧
      volume (cornerTile (2 + √2 * r) e ∩ disk r) = 0 := by
  have hs : 0 < √2 := by positivity
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpos : 0 < √2 * r := by positivity
  refine ⟨isUnitSquare_cornerTile _ e, cornerTile_subset_board _ (by linarith) e, ?_⟩
  refine measure_mono_null (t := {(sgn e.1 * (√2 * r / 2), sgn e.2 * (√2 * r / 2))}) ?_
    (by rw [← singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_singleton, zero_mul])
  rintro ⟨x, y⟩ ⟨⟨hx, _, hy, _⟩, hd⟩
  simp only [disk, mem_ofPred_eq] at hx hy hd
  have s1 := sgn_sq e.1
  have s2 := sgn_sq e.2
  set m := √2 * r / 2 with hm
  have hm0 : 0 < m := by positivity
  have hm2 : 2 * m ^ 2 = r ^ 2 := by rw [hm]; linear_combination (r ^ 2 / 2) * h2
  have hx' : m ≤ sgn e.1 * x := by linarith
  have hy' : m ≤ sgn e.2 * y := by linarith
  have ex : (sgn e.1 * x) ^ 2 = x ^ 2 := by linear_combination x ^ 2 * s1
  have ey : (sgn e.2 * y) ^ 2 = y ^ 2 := by linear_combination y ^ 2 * s2
  have fx : sgn e.1 * x = m := by nlinarith
  have fy : sgn e.2 * y = m := by nlinarith
  simp only [mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rw [← fx]; linear_combination (-x) * s1
  · rw [← fy]; linear_combination (-y) * s2

end FiveSquares
