import FiveSquares.DistanceBound

/-!
# Geometry of tiles

Containment in the board, interiors, and the two special shapes that occur at equality.
-/

open Set Real Topology

namespace FiveSquares

/-- The point with coordinates `(a, b)` in the turned frame. -/
lemma frame_mem_tile {cx cy c s a b : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    (cx + (a * c - b * s), cy + (a * s + b * c)) ∈ tile cx cy c s := by
  constructor
  · have : c * (cx + (a * c - b * s) - cx) + s * (cy + (a * s + b * c) - cy) = a := by
      linear_combination a * h
    simpa only [this] using ha
  · have : -s * (cx + (a * c - b * s) - cx) + c * (cy + (a * s + b * c) - cy) = b := by
      linear_combination b * h
    simpa only [this] using hb

/-- A half-unit multiple of `x` equal to `|x|/2`. -/
lemma exists_half_sign (x : ℝ) : ∃ a : ℝ, |a| ≤ 1 / 2 ∧ a * x = |x| / 2 := by
  rcases le_total 0 x with h | h
  · exact ⟨1 / 2, by rw [abs_of_pos] <;> norm_num, by rw [abs_of_nonneg h]; ring⟩
  · exact ⟨-(1 / 2), by rw [abs_neg, abs_of_pos] <;> norm_num,
      by rw [abs_of_nonpos h]; ring⟩

/-- **Containment** (paper, equation (2)). A unit square lies in `board L` exactly
when both coordinates of its centre have magnitude at most `(L - u)/2`. -/
theorem tile_subset_board_iff {L cx cy c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    tile cx cy c s ⊆ board L ↔
      |cx| ≤ (L - (|c| + |s|)) / 2 ∧ |cy| ≤ (L - (|c| + |s|)) / 2 := by
  constructor
  · intro hs
    obtain ⟨a, ha, ha'⟩ := exists_half_sign c
    obtain ⟨b, hb, hb'⟩ := exists_half_sign s
    have na : |-a| ≤ 1 / 2 := by rwa [abs_neg]
    have nb : |-b| ≤ 1 / 2 := by rwa [abs_neg]
    have e1 := (abs_le.mp (hs (frame_mem_tile (cx := cx) (cy := cy) h ha nb)).1).2
    have e2 := (abs_le.mp (hs (frame_mem_tile (cx := cx) (cy := cy) h na hb)).1).1
    have e3 := (abs_le.mp (hs (frame_mem_tile (cx := cx) (cy := cy) h hb ha)).2).2
    have e4 := (abs_le.mp (hs (frame_mem_tile (cx := cx) (cy := cy) h nb na)).2).1
    simp only at e1 e2 e3 e4
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rintro ⟨hx, hy⟩ p ⟨h1, h2⟩
    set a := c * (p.1 - cx) + s * (p.2 - cy) with ha
    set b := -s * (p.1 - cx) + c * (p.2 - cy) with hb
    have ex : p.1 = cx + (a * c - b * s) := by
      rw [ha, hb]; linear_combination (cx - p.1) * h
    have ey : p.2 = cy + (a * s + b * c) := by
      rw [ha, hb]; linear_combination (cy - p.2) * h
    have t1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg c)
    have t2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg s)
    have t3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg s)
    have t4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg c)
    have t5 := abs_sub (a * c) (b * s)
    have t6 := abs_add_le (a * s) (b * c)
    have t7 := abs_add_le cx (a * c - b * s)
    have t8 := abs_add_le cy (a * s + b * c)
    simp only [abs_mul] at t5 t6
    refine ⟨?_, ?_⟩
    · rw [ex]; linarith
    · rw [ey]; linarith

/-- Points with both turned coordinates strictly below `1/2` are interior. -/
lemma mem_interior_tile {cx cy c s : ℝ} {p : Plane}
    (h1 : |c * (p.1 - cx) + s * (p.2 - cy)| < 1 / 2)
    (h2 : |-s * (p.1 - cx) + c * (p.2 - cy)| < 1 / 2) :
    p ∈ interior (tile cx cy c s) := by
  have ho : IsOpen {q : Plane | |c * (q.1 - cx) + s * (q.2 - cy)| < 1 / 2 ∧
      |-s * (q.1 - cx) + c * (q.2 - cy)| < 1 / 2} := by
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt (by fun_prop) continuous_const
  exact interior_maximal (fun q hq => ⟨hq.1.le, hq.2.le⟩) ho ⟨h1, h2⟩

lemma interior_tile_nonempty (cx cy c s : ℝ) : (interior (tile cx cy c s)).Nonempty :=
  ⟨(cx, cy), mem_interior_tile (by simp) (by simp)⟩

/-- An open set that meets a tile meets the interior of the tile. -/
lemma inter_interior_nonempty {cx cy c s : ℝ} {U : Set Plane} (hU : IsOpen U)
    {z : Plane} (hz : z ∈ tile cx cy c s) (hzU : z ∈ U) :
    (U ∩ interior (tile cx cy c s)).Nonempty := by
  -- slide from `z` towards the centre
  let f : ℝ → Plane := fun t => (cx + t * (z.1 - cx), cy + t * (z.2 - cy))
  have hf : Continuous f := by fun_prop
  have hf1 : f 1 = z := by ext <;> simp [f]
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), f t ∈ U :=
    (hf.continuousAt.eventually_mem (hU.mem_nhds (hf1 ▸ hzU))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨t, htU, ht0, ht1⟩ := (hev.and hpos).exists
  refine ⟨f t, htU, mem_interior_tile ?_ ?_⟩
  · have : c * ((f t).1 - cx) + s * ((f t).2 - cy)
        = t * (c * (z.1 - cx) + s * (z.2 - cy)) := by simp only [f]; ring
    rw [this, abs_mul, abs_of_pos ht0]
    nlinarith [hz.1, abs_nonneg (c * (z.1 - cx) + s * (z.2 - cy))]
  · have : -s * ((f t).1 - cx) + c * ((f t).2 - cy)
        = t * (-s * (z.1 - cx) + c * (z.2 - cy)) := by simp only [f]; ring
    rw [this, abs_mul, abs_of_pos ht0]
    nlinarith [hz.2, abs_nonneg (-s * (z.1 - cx) + c * (z.2 - cy))]

/-- If two tiles have disjoint interiors, no point of the first is interior to the second. -/
lemma not_mem_interior_of_disjoint {cx cy c s : ℝ} {T : Set Plane}
    (hd : Disjoint (interior (tile cx cy c s)) (interior T))
    {z : Plane} (hz : z ∈ tile cx cy c s) : z ∉ interior T := by
  intro hzT
  obtain ⟨q, hq1, hq2⟩ := inter_interior_nonempty isOpen_interior hz hzT
  exact Set.disjoint_left.mp hd hq2 hq1

/-- The open disk of radius `1/2` about the centre of a unit square is in its interior. -/
lemma mem_interior_of_dist_lt {px py c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {z : Plane}
    (hz : (z.1 - px) ^ 2 + (z.2 - py) ^ 2 < (1 / 2) ^ 2) : z ∈ interior (tile px py c s) := by
  have key : (c * (z.1 - px) + s * (z.2 - py)) ^ 2 + (-s * (z.1 - px) + c * (z.2 - py)) ^ 2
      = (z.1 - px) ^ 2 + (z.2 - py) ^ 2 := by
    linear_combination ((z.1 - px) ^ 2 + (z.2 - py) ^ 2) * h
  apply mem_interior_tile
  · apply abs_lt_of_sq_lt_sq _ (by norm_num)
    nlinarith [sq_nonneg (-s * (z.1 - px) + c * (z.2 - py))]
  · apply abs_lt_of_sq_lt_sq _ (by norm_num)
    nlinarith [sq_nonneg (c * (z.1 - px) + s * (z.2 - py))]

/-- A tile whose interior is disjoint from that of a unit square centred at `P`
stays at distance at least `1/2` from `P`. -/
lemma far_of_disjoint {cx cy c s px py c' s' : ℝ} (h' : c' ^ 2 + s' ^ 2 = 1)
    (hd : Disjoint (interior (tile cx cy c s)) (interior (tile px py c' s'))) :
    ∀ z ∈ tile cx cy c s, (1 / 2) ^ 2 ≤ (z.1 - px) ^ 2 + (z.2 - py) ^ 2 := by
  intro z hz
  by_contra hc
  exact not_mem_interior_of_disjoint hd hz (mem_interior_of_dist_lt h' (not_le.mp hc))

/-- A unit square with span `1` is axis-parallel. -/
lemma tile_eq_of_span_one {cx cy c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hu : |c| + |s| = 1) :
    tile cx cy c s = {p | |p.1 - cx| ≤ 1 / 2 ∧ |p.2 - cy| ≤ 1 / 2} := by
  have hcs : |c| * |s| = 0 := by nlinarith [sq_abs c, sq_abs s]
  rcases mul_eq_zero.mp hcs with h0 | h0
  · have hc : c = 0 := abs_eq_zero.mp h0
    have hs : |s| = 1 := by linarith
    ext p
    simp only [tile, mem_setOf_eq, hc, zero_mul, zero_add, add_zero, abs_mul, abs_neg, hs, one_mul]
    exact and_comm
  · have hs : s = 0 := abs_eq_zero.mp h0
    have hc : |c| = 1 := by linarith
    ext p
    simp only [tile, mem_setOf_eq, hs, neg_zero, zero_mul, zero_add, add_zero, abs_mul, hc, one_mul]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

/-- An axis-parallel tile with centre `(±(L-1)/2, ±(L-1)/2)` is a corner tile. -/
lemma tile_eq_cornerTile {L cx cy c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hu : |c| + |s| = 1)
    {e : Bool × Bool} (hx : cx = sgn e.1 * ((L - 1) / 2)) (hy : cy = sgn e.2 * ((L - 1) / 2)) :
    tile cx cy c s = cornerTile L e := by
  rw [tile_eq_of_span_one h hu]
  obtain ⟨e1, e2⟩ := e
  ext p
  simp only [cornerTile, mem_setOf_eq, abs_le, hx, hy]
  cases e1 <;> cases e2 <;> simp only [sgn] <;>
    constructor <;> (intro hp; obtain ⟨_, _⟩ := hp) <;>
    simp_all only [Bool.false_eq_true, if_true, if_false] <;>
    refine ⟨?_, ?_⟩ <;> first
      | linarith
      | (refine ⟨?_, ?_⟩ <;> linarith)
      | (refine ⟨?_, ?_, ?_⟩ <;> linarith)

/-- A real number of magnitude `a` is `±a`. -/
lemma exists_sgn {x a : ℝ} (h : |x| = a) : ∃ b, x = sgn b * a := by
  rcases le_total 0 x with hx | hx
  · exact ⟨true, by rw [abs_of_nonneg hx] at h; simp [sgn, h]⟩
  · exact ⟨false, by rw [abs_of_nonpos hx] at h; simp [sgn, ← h]⟩

lemma inv_sqrt_two_sq : (1 / √2) ^ 2 = 1 / 2 := by
  rw [div_pow, sq_sqrt (by norm_num)]; norm_num

lemma inv_sqrt_two_pos : 0 < 1 / √2 := by positivity

/-- A unit square centred at the origin whose sides make 45° with the axes is the diamond. -/
lemma tile_eq_diamond {c s : ℝ} (hc : c ^ 2 = 1 / 2) (hs : s ^ 2 = 1 / 2) :
    tile 0 0 c s = diamond := by
  have hh := inv_sqrt_two_sq
  have hp := inv_sqrt_two_pos
  set h := 1 / √2
  have half : (1 : ℝ) / 2 = h * h := by rw [← hh]; ring
  have scale : ∀ t : ℝ, |h * t| ≤ 1 / 2 ↔ |t| ≤ h := fun t => by
    rw [abs_mul, abs_of_pos hp, half, mul_le_mul_iff_right₀ hp]
  have ec : c = h ∨ c = -h := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hc, hh])
  have es : s = h ∨ s = -h := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs, hh])
  have norm1 : ∀ x y : ℝ, (|x + y| ≤ h ∧ |x - y| ≤ h) ↔ |x| + |y| ≤ h := fun x y => by
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_le] at h1 h2
      rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases y with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rw [e, e'] <;> linarith
    · intro h1
      exact ⟨(abs_add_le x y).trans h1, (abs_sub x y).trans h1⟩
  ext ⟨x, y⟩
  simp only [tile, diamond, mem_setOf_eq, sub_zero]
  rw [← norm1]
  have a1 : |h * x + h * y| ≤ 1 / 2 ↔ |x + y| ≤ h := by rw [← mul_add, scale]
  have a2 : |h * x + -h * y| ≤ 1 / 2 ↔ |x - y| ≤ h := by
    rw [show h * x + -h * y = h * (x - y) by ring, scale]
  have a3 : |-h * x + h * y| ≤ 1 / 2 ↔ |x - y| ≤ h := by
    rw [show -h * x + h * y = -(h * (x - y)) by ring, abs_neg, scale]
  have a4 : |-h * x + -h * y| ≤ 1 / 2 ↔ |x + y| ≤ h := by
    rw [show -h * x + -h * y = -(h * (x + y)) by ring, abs_neg, scale]
  rcases ec with rfl | rfl <;> rcases es with rfl | rfl <;>
    simp only [neg_neg, a1, a2, a3, a4] <;> tauto

end FiveSquares
