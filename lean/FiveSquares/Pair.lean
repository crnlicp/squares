import FiveSquares.Geometry

/-!
# Steps 2 and 3: the central disk and the pair in a common quadrant
-/

open Set Real

namespace FiveSquares

/-- **Central disk bound**, distance form (note, §2). If a unit square in `board L`
keeps distance at least `r > 0` from the centre of the board, then `L ≥ 2 + √2 r`,
and at equality it is a corner tile. -/
theorem disk_bound_of_far {L r : ℝ} {S : Set Plane} (hS : IsUnitSquare S) (hL : S ⊆ board L)
    (hr : 0 < r) (far : ∀ z ∈ S, r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) :
    2 + √2 * r ≤ L ∧ (L = 2 + √2 * r → ∃ e, S = cornerTile L e) := by
  obtain ⟨cx, cy, θ, rfl⟩ := hS
  have h := cos_sq_add_sin_sq θ
  obtain ⟨hx, hy⟩ := (tile_subset_board_iff h).mp hL
  have hb := side_bound (px := 0) (py := 0) h hr (by simpa using hx) (by simpa using hy)
    (by simpa [unitSquare] using far)
  refine ⟨hb.1, fun hE => ?_⟩
  obtain ⟨hu, ex, ey⟩ := hb.2 hE
  rw [zero_sub, abs_neg] at ex ey
  obtain ⟨e1, h1⟩ := exists_sgn ex
  obtain ⟨e2, h2⟩ := exists_sgn ey
  exact ⟨(e1, e2), tile_eq_cornerTile h hu h1 h2⟩

lemma sqrt_two_half : √2 * (1 / 2) = 1 / √2 := by
  have : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  field_simp
  linarith

/-- `K = 2 + √2 · (1/2)`: the disk bound with `r = 1/2`. -/
lemma K_eq : K = 2 + √2 * (1 / 2) := by rw [sqrt_two_half, K]

/-- Two reals of the same sign, bounded by `a` and `b ≤ a`, differ by at most `a`. -/
lemma abs_sub_le_of_same_sign {x y a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ σ * x) (hy : 0 ≤ σ * y) (hxa : |x| ≤ a) (hyb : |y| ≤ b) (hba : b ≤ a) :
    |y - x| ≤ a := by
  rw [abs_le] at *
  rcases hσ with rfl | rfl <;> constructor <;> linarith

/-- If moreover `b < a` and the difference is exactly `a`, then `y = 0` and `x = σ a`. -/
lemma extreme_of_same_sign {x y a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ σ * x) (hy : 0 ≤ σ * y) (hxa : |x| ≤ a) (hyb : |y| ≤ b) (hba : b < a)
    (h : |y - x| = a) : x = σ * a ∧ y = 0 := by
  rw [abs_le] at hxa hyb
  rcases hσ with rfl | rfl <;> rcases abs_cases (y - x) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    constructor <;> linarith

lemma sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

/-- The turned coordinate `a x + b y` of a point `(±q/2, ±q/2)` with `q = 1/√2` is below
`1/2` in magnitude, unless `2 a b = ±1`. -/
lemma abs_vertex_lt {a b q : ℝ} (hq : q ^ 2 = 1 / 2) (h : a ^ 2 + b ^ 2 = 1)
    (lo : -1 < 2 * (a * b)) (hi : 2 * (a * b) < 1) (σ τ : Bool) :
    |a * (-(sgn σ * (q / 2))) + b * (-(sgn τ * (q / 2)))| < 1 / 2 := by
  apply abs_lt_of_sq_lt_sq _ (by norm_num)
  have e : (a * (-(sgn σ * (q / 2))) + b * (-(sgn τ * (q / 2)))) ^ 2
      = 1 / 8 * (1 + sgn σ * sgn τ * (2 * (a * b))) := by
    linear_combination (a ^ 2 * q ^ 2 / 4) * sgn_sq σ + (b ^ 2 * q ^ 2 / 4) * sgn_sq τ +
      (1 / 4 * (a ^ 2 + b ^ 2 + sgn σ * sgn τ * (2 * (a * b)))) * hq + (1 / 8) * h
  rw [e]
  rcases sgn_cases σ with hs | hs <;> rcases sgn_cases τ with ht | ht <;>
    rw [hs, ht] <;> linarith

/-- The pair lemma with the tile of smaller span first. -/
theorem pair_ordered {L cx cy c s px py c' s' : ℝ} (e : Bool × Bool)
    (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1) (huv : |c| + |s| ≤ |c'| + |s'|)
    (hS : tile cx cy c s ⊆ board L) (hT : tile px py c' s' ⊆ board L)
    (hd : Disjoint (interior (tile cx cy c s)) (interior (tile px py c' s')))
    (qx : 0 ≤ sgn e.1 * cx) (qy : 0 ≤ sgn e.2 * cy)
    (qx' : 0 ≤ sgn e.1 * px) (qy' : 0 ≤ sgn e.2 * py) :
    K ≤ L ∧ (L = K → tile cx cy c s = cornerTile K e ∧ tile px py c' s' = diamond) := by
  obtain ⟨hx, hy⟩ := (tile_subset_board_iff h).mp hS
  obtain ⟨hx', hy'⟩ := (tile_subset_board_iff h').mp hT
  have dx := abs_sub_le_of_same_sign (sgn_cases e.1) qx qx' hx hx' (by linarith)
  have dy := abs_sub_le_of_same_sign (sgn_cases e.2) qy qy' hy hy' (by linarith)
  obtain ⟨hle, heq⟩ := side_bound h (by norm_num : (0 : ℝ) < 1 / 2) dx dy (far_of_disjoint h' hd)
  rw [← K_eq] at hle heq
  refine ⟨hle, fun hL => ?_⟩
  obtain ⟨hu, ex, ey⟩ := heq hL
  subst hL
  have hq := inv_sqrt_two_sq
  have hp := inv_sqrt_two_pos
  have hKq : K = 2 + 1 / √2 := rfl
  set q := 1 / √2
  -- the vertex of `S` nearest to `P` is at displacement `(±q/2, ±q/2)`
  obtain ⟨σ, hσ⟩ := exists_sgn ex
  obtain ⟨τ, hτ⟩ := exists_sgn ey
  have hvertex : ((px - sgn σ * (q / 2), py - sgn τ * (q / 2)) : Plane) ∈ tile cx cy c s := by
    rw [tile_eq_of_span_one h hu]
    have e1 : px - sgn σ * (q / 2) - cx = sgn σ * (1 / 2) := by
      rw [hKq] at hσ; linear_combination hσ
    have e2 : py - sgn τ * (q / 2) - cy = sgn τ * (1 / 2) := by
      rw [hKq] at hτ; linear_combination hτ
    simp only [mem_ofPred_eq, e1, e2, abs_mul, abs_sgn]
    norm_num
  -- it is not interior to `T`, which forces `T` to have tilt 45°
  have hnot := not_mem_interior_of_disjoint hd hvertex
  have hsq : 2 * (c' * s') = 1 ∨ 2 * (c' * s') = -1 := by
    have lo : -1 ≤ 2 * (c' * s') := by nlinarith [sq_nonneg (c' + s')]
    have hi : 2 * (c' * s') ≤ 1 := by nlinarith [sq_nonneg (c' - s')]
    by_contra hc
    rw [not_or] at hc
    have lo' : -1 < 2 * (c' * s') := lt_of_le_of_ne lo (Ne.symm hc.2)
    have hi' : 2 * (c' * s') < 1 := lt_of_le_of_ne hi hc.1
    apply hnot
    have v1 := abs_vertex_lt hq h' lo' hi' σ τ
    have v2 := abs_vertex_lt (a := -s') (b := c') hq (by linarith) (by linarith) (by linarith) σ τ
    exact mem_interior_tile (by simpa only [sub_sub_cancel_left] using v1)
      (by simpa only [sub_sub_cancel_left] using v2)
  have hprod : (c' * s') ^ 2 = 1 / 4 := by
    rcases hsq with h1 | h1
    · rw [show c' * s' = 1 / 2 by linarith]; norm_num
    · rw [show c' * s' = -(1 / 2) by linarith]; norm_num
  have hc2 : c' ^ 2 = 1 / 2 := by
    have : (c' ^ 2 - 1 / 2) ^ 2 = 0 := by
      have hs2 : s' ^ 2 = 1 - c' ^ 2 := by linarith
      rw [mul_pow, hs2] at hprod
      linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  have hs2 : s' ^ 2 = 1 / 2 := by linarith
  -- so the span of `T` exceeds `1`, and `P` has less room than `C`
  have hv : 1 < |c'| + |s'| := by
    have : 0 < |c'| * |s'| := by
      rw [← abs_mul, abs_pos]
      intro h0
      rw [h0] at hprod
      norm_num at hprod
    nlinarith [sq_abs c', sq_abs s', abs_nonneg c', abs_nonneg s']
  rw [hu] at hx hy
  obtain ⟨X, X'⟩ := extreme_of_same_sign (sgn_cases e.1) qx qx' hx hx' (by linarith) ex
  obtain ⟨Y, Y'⟩ := extreme_of_same_sign (sgn_cases e.2) qy qy' hy hy' (by linarith) ey
  refine ⟨tile_eq_cornerTile h hu X Y, ?_⟩
  rw [X', Y']
  exact tile_eq_diamond hc2 hs2

/-- **Two squares in a common quadrant** (paper, Lemma 6). If the centres of two unit
squares in `board L` with disjoint interiors lie in the closed quadrant `e`, then
`K ≤ L`. At equality one of them is the diamond and the other the corner tile of `e`. -/
theorem pair_bound {L cx cy θ px py φ : ℝ} (e : Bool × Bool)
    (hS : unitSquare cx cy θ ⊆ board L) (hT : unitSquare px py φ ⊆ board L)
    (hd : Disjoint (interior (unitSquare cx cy θ)) (interior (unitSquare px py φ)))
    (qx : 0 ≤ sgn e.1 * cx) (qy : 0 ≤ sgn e.2 * cy)
    (qx' : 0 ≤ sgn e.1 * px) (qy' : 0 ≤ sgn e.2 * py) :
    K ≤ L ∧ (L = K →
      (unitSquare cx cy θ = cornerTile K e ∧ unitSquare px py φ = diamond) ∨
      (unitSquare px py φ = cornerTile K e ∧ unitSquare cx cy θ = diamond)) := by
  rcases le_total (|cos θ| + |sin θ|) (|cos φ| + |sin φ|) with huv | huv
  · obtain ⟨h1, h2⟩ := pair_ordered e (cos_sq_add_sin_sq θ) (cos_sq_add_sin_sq φ) huv hS hT hd
      qx qy qx' qy'
    exact ⟨h1, fun hL => Or.inl (h2 hL)⟩
  · obtain ⟨h1, h2⟩ := pair_ordered e (cos_sq_add_sin_sq φ) (cos_sq_add_sin_sq θ) huv hT hS
      hd.symm qx' qy' qx qy
    exact ⟨h1, fun hL => Or.inr (h2 hL)⟩

end FiveSquares
