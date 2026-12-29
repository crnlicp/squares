import FiveSquares.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Step 1: the distance bound

A unit square with span `u = |c| + |s|` contains the concentric axis-parallel
square of side `1/u`. So a point whose coordinates differ from the centre by at
most `(L - u)/2` is within `(L - u - 1/u)/2` of the tile in each coordinate, and
`u + 1/u ≥ 2` turns this into a bound which does not depend on the tilt.
-/

open Set Real

namespace FiveSquares

/-- The span of a unit square is at least `1`. -/
lemma one_le_span {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : 1 ≤ |c| + |s| := by
  nlinarith [abs_nonneg c, abs_nonneg s, sq_abs c, sq_abs s,
    mul_nonneg (abs_nonneg c) (abs_nonneg s)]

/-- `u + 1/u ≥ 2`. -/
lemma two_le_add_inv {u : ℝ} (hu : 0 < u) : 2 ≤ u + 1 / u := by
  have h : u + 1 / u - 2 = (u - 1) ^ 2 / u := by field_simp; ring
  have : 0 ≤ (u - 1) ^ 2 / u := by positivity
  linarith

/-- Equality in `u + 1/u ≥ 2` forces `u = 1`. -/
lemma eq_one_of_add_inv_le {u : ℝ} (hu : 0 < u) (h : u + 1 / u ≤ 2) : u = 1 := by
  have h1 : u + 1 / u - 2 = (u - 1) ^ 2 / u := by field_simp; ring
  have h2 : (u - 1) ^ 2 / u ≤ 0 := by linarith
  have h3 : (u - 1) ^ 2 ≤ 0 := by
    by_contra hc
    exact absurd (div_pos (not_le.mp hc) hu) (not_lt.mpr h2)
  have h4 : u - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h3 (sq_nonneg _))
  linarith

/-- The point of `[-w, w]` nearest to `d` is at distance `max 0 (|d| - w)`. -/
lemma exists_clamp (d : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ z, |z| ≤ w ∧ |z - d| = max 0 (|d| - w) := by
  rcases le_total |d| w with h | h
  · exact ⟨d, h, by simp [h]⟩
  · rw [max_eq_right (by linarith)]
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd] at h ⊢
      exact ⟨w, by rw [abs_of_nonneg hw], by rw [abs_of_nonpos (by linarith)]; ring⟩
    · rw [abs_of_nonpos hd] at h ⊢
      exact ⟨-w, by rw [abs_neg, abs_of_nonneg hw],
        by rw [abs_of_nonneg (by linarith)]; ring⟩

/-- The inscribed square: the axis-parallel square of side `1/u` with the same
centre lies in the tile. -/
lemma mem_tile_of_inscribed {cx cy c s x y : ℝ} (hu : 0 < |c| + |s|)
    (hx : |x| ≤ 1 / (2 * (|c| + |s|))) (hy : |y| ≤ 1 / (2 * (|c| + |s|))) :
    (cx + x, cy + y) ∈ tile cx cy c s := by
  have key : |c| * (1 / (2 * (|c| + |s|))) + |s| * (1 / (2 * (|c| + |s|))) = 1 / 2 := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left hy (abs_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left hx (abs_nonneg s)
  have h4 := mul_le_mul_of_nonneg_left hy (abs_nonneg c)
  have h5 := abs_add_le (c * x) (s * y)
  have h6 := abs_add_le (-s * x) (c * y)
  simp only [abs_mul, abs_neg] at h5 h6
  constructor <;> simp only [add_sub_cancel_left] <;> linarith

/-- A point of the tile whose coordinates are as close to those of `P` as the
inscribed square allows. -/
lemma exists_near {cx cy c s : ℝ} (hu : 0 < |c| + |s|) (px py : ℝ) :
    ∃ z ∈ tile cx cy c s,
      |z.1 - px| = max 0 (|px - cx| - 1 / (2 * (|c| + |s|))) ∧
      |z.2 - py| = max 0 (|py - cy| - 1 / (2 * (|c| + |s|))) := by
  have hw : 0 ≤ 1 / (2 * (|c| + |s|)) := by positivity
  obtain ⟨x, hx, hx'⟩ := exists_clamp (px - cx) hw
  obtain ⟨y, hy, hy'⟩ := exists_clamp (py - cy) hw
  refine ⟨_, mem_tile_of_inscribed hu hx hy, ?_, ?_⟩
  · rw [← hx']; congr 1; ring
  · rw [← hy']; congr 1; ring

/-- **The distance bound** (note, §1): `√2 · dist(P, S) ≤ max(0, L - 2)`. The
distance is bounded by exhibiting a point `z` of the tile. -/
theorem distance_bound {L cx cy c s px py : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (hx : |px - cx| ≤ (L - (|c| + |s|)) / 2) (hy : |py - cy| ≤ (L - (|c| + |s|)) / 2) :
    ∃ z ∈ tile cx cy c s,
      √2 * √((z.1 - px) ^ 2 + (z.2 - py) ^ 2) ≤ max 0 (L - 2) := by
  have hu1 := one_le_span h
  have hu : 0 < |c| + |s| := by linarith
  obtain ⟨z, hz, h1, h2⟩ := exists_near (cx := cx) (cy := cy) hu px py
  refine ⟨z, hz, ?_⟩
  have hw : 1 / (2 * (|c| + |s|)) = 1 / (|c| + |s|) / 2 := by field_simp
  have h2u := two_le_add_inv hu
  have b1 : |z.1 - px| ≤ max 0 (L - 2) / 2 := by
    rw [h1, hw]
    refine max_le (by positivity) ?_
    have := le_max_right 0 (L - 2)
    linarith
  have b2 : |z.2 - py| ≤ max 0 (L - 2) / 2 := by
    rw [h2, hw]
    refine max_le (by positivity) ?_
    have := le_max_right 0 (L - 2)
    linarith
  rw [← sqrt_mul (by norm_num)]
  apply sqrt_le_iff.mpr
  refine ⟨le_max_left _ _, ?_⟩
  have m1 := mul_self_le_mul_self (abs_nonneg _) b1
  have m2 := mul_self_le_mul_self (abs_nonneg _) b2
  rw [abs_mul_abs_self] at m1 m2
  nlinarith

/-- The form of the distance bound used below. If every point of the tile is at
distance at least `r > 0` from `P`, then `L ≥ 2 + √2 r`. At equality the tile is
axis-parallel and `P` is at the extreme displacement in both coordinates. -/
theorem side_bound {L cx cy c s px py r : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hr : 0 < r)
    (hx : |px - cx| ≤ (L - (|c| + |s|)) / 2) (hy : |py - cy| ≤ (L - (|c| + |s|)) / 2)
    (far : ∀ z ∈ tile cx cy c s, r ^ 2 ≤ (z.1 - px) ^ 2 + (z.2 - py) ^ 2) :
    2 + √2 * r ≤ L ∧
      (L = 2 + √2 * r →
        |c| + |s| = 1 ∧ |px - cx| = (L - 1) / 2 ∧ |py - cy| = (L - 1) / 2) := by
  have hu1 := one_le_span h
  set u := |c| + |s| with hudef
  have hu : 0 < u := by linarith
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  obtain ⟨z, hz, h1, h2⟩ := exists_near (cx := cx) (cy := cy) hu px py
  rw [← hudef] at h1 h2
  have hw : 1 / (2 * u) = 1 / u / 2 := by field_simp
  have hf := far z hz
  rw [← sq_abs (z.1 - px), ← sq_abs (z.2 - py), h1, h2] at hf
  have h2u := two_le_add_inv hu
  -- the largest possible gap in one coordinate
  set m := (L - u) / 2 - 1 / (2 * u) with hm
  set a := |px - cx| - 1 / (2 * u) with ha
  set b := |py - cy| - 1 / (2 * u) with hb
  have ham : a ≤ m := by linarith
  have hbm : b ≤ m := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hmpos : 0 < m := by
    by_contra hc
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hf
    linarith
  have ha' : max 0 a ≤ m := max_le hmpos.le ham
  have hb' : max 0 b ≤ m := max_le hmpos.le hbm
  have ha0 : 0 ≤ max 0 a := le_max_left _ _
  have hb0 : 0 ≤ max 0 b := le_max_left _ _
  have sa : (max 0 a) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ha0 ha' 2
  have sb : (max 0 b) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hb0 hb' 2
  have hrm : √2 * r ≤ 2 * m := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow, hsq]
    linarith
  have h2m : 2 * m = L - (u + 1 / u) := by rw [hm, hw]; ring
  refine ⟨by linarith, fun hL => ?_⟩
  have hu' : u = 1 := eq_one_of_add_inv_le hu (by linarith)
  have hrm' : √2 * r = 2 * m := by linarith
  have hrs : r ^ 2 = 2 * m ^ 2 := by
    have := congrArg (· ^ 2) hrm'
    simp only [mul_pow, hsq] at this
    linarith
  have ea : m ≤ max 0 a := le_of_sq_le_sq (by linarith) ha0
  have eb : m ≤ max 0 b := le_of_sq_le_sq (by linarith) hb0
  have ea' : m ≤ a := (le_max_iff.mp ea).resolve_left (by linarith)
  have eb' : m ≤ b := (le_max_iff.mp eb).resolve_left (by linarith)
  have hma : a = m := le_antisymm ham ea'
  have hmb : b = m := le_antisymm hbm eb'
  refine ⟨hu', ?_, ?_⟩
  · rw [← hu']; linarith
  · rw [← hu']; linarith

end FiveSquares
