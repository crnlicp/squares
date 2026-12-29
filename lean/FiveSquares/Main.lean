import FiveSquares.Pair
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Optimality and uniqueness of the five-square packing (paper, Theorem 7)
-/

open Set Real

namespace FiveSquares

/-! ### The packing exists -/

lemma isUnitSquare_diamond : IsUnitSquare diamond := by
  refine ⟨0, 0, π / 4, (tile_eq_diamond ?_ ?_).symm⟩
  · rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
  · rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num

lemma isUnitSquare_cornerTile (L : ℝ) (e : Bool × Bool) : IsUnitSquare (cornerTile L e) :=
  ⟨_, _, 0, (tile_eq_cornerTile (by simp) (by simp) rfl rfl).symm⟩

lemma cornerTile_subset_board (L : ℝ) (hL : 1 ≤ L) (e : Bool × Bool) :
    cornerTile L e ⊆ board L := by
  rintro p ⟨h1, h2, h3, h4⟩
  constructor
  · rw [← one_mul |p.1|, ← abs_sgn e.1, ← abs_mul, abs_le]; constructor <;> linarith
  · rw [← one_mul |p.2|, ← abs_sgn e.2, ← abs_mul, abs_le]; constructor <;> linarith

lemma inv_sqrt_two_lt_one : 1 / √2 < 1 := by
  nlinarith [inv_sqrt_two_sq, inv_sqrt_two_pos]

lemma diamond_subset_board : diamond ⊆ board K := by
  intro p hp
  have h1 : |p.1| + |p.2| ≤ 1 / √2 := hp
  have h2 := inv_sqrt_two_lt_one
  have h3 := inv_sqrt_two_pos
  have hK : K = 2 + 1 / √2 := rfl
  constructor <;> linarith [abs_nonneg p.1, abs_nonneg p.2]

/-- Different corner tiles are disjoint. -/
lemma cornerTile_disjoint {e e' : Bool × Bool} (h : e ≠ e') :
    Disjoint (cornerTile K e) (cornerTile K e') := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, _, h2, _⟩ ⟨h3, _, h4, _⟩
  have hp := inv_sqrt_two_pos
  have hK : K = 2 + 1 / √2 := rfl
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    first
      | exact h rfl
      | (simp only [sgn, Bool.false_eq_true, ite_true, ite_false] at h1 h2 h3 h4; linarith)

/-- Interior points of the diamond satisfy the strict inequality. -/
lemma lt_of_mem_interior_diamond {p : Plane} (hp : p ∈ interior diamond) :
    |p.1| + |p.2| < 1 / √2 := by
  -- push `p` outwards along both axes
  obtain ⟨a, _, ha⟩ : ∃ a : ℝ, True ∧ ∀ t : ℝ, 0 ≤ t → |p.1 + t * a| = |p.1| + t := by
    rcases le_total 0 p.1 with h | h
    · exact ⟨1, trivial, fun t ht => by
        rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; ring⟩
    · exact ⟨-1, trivial, fun t ht => by
        rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]; ring⟩
  have hf : Continuous fun t : ℝ => ((p.1 + t * a, p.2) : Plane) := by fun_prop
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ((p.1 + t * a, p.2) : Plane) ∈ interior diamond :=
    (hf.continuousAt.eventually_mem
      (isOpen_interior.mem_nhds (by simpa using hp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  have h1 : |p.1 + t * a| + |p.2| ≤ 1 / √2 := interior_subset ht
  rw [ha t ht0'.le] at h1
  linarith

lemma cornerTile_disjoint_interior_diamond (e : Bool × Bool) :
    Disjoint (cornerTile K e) (interior diamond) := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, _, h2, _⟩ hp
  have hlt := lt_of_mem_interior_diamond hp
  have hK : K = 2 + 1 / √2 := rfl
  have a1 : sgn e.1 * p.1 ≤ |p.1| := by
    have := le_abs_self (sgn e.1 * p.1); rwa [abs_mul, abs_sgn, one_mul] at this
  have a2 : sgn e.2 * p.2 ≤ |p.2| := by
    have := le_abs_self (sgn e.2 * p.2); rwa [abs_mul, abs_sgn, one_mul] at this
  linarith

lemma optimalPacking_cases (i : Fin 5) :
    optimalPacking i = diamond ∨ ∃ e, optimalPacking i = cornerTile K e := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma exists_optimalPacking_eq (e : Bool × Bool) : ∃ i, optimalPacking i = cornerTile K e := by
  obtain ⟨a, b⟩ := e
  cases a <;> cases b
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

/-- **Theorem 7 (i).** The diamond and the four corner tiles pack `board K`. -/
theorem optimalPacking_isPacking : IsPacking K optimalPacking where
  isUnitSquare i := by
    rcases optimalPacking_cases i with h | ⟨e, h⟩ <;> rw [h]
    · exact isUnitSquare_diamond
    · exact isUnitSquare_cornerTile K e
  subset_board i := by
    rcases optimalPacking_cases i with h | ⟨e, h⟩ <;> rw [h]
    · exact diamond_subset_board
    · exact cornerTile_subset_board K (by have := inv_sqrt_two_pos; unfold K; linarith) e
  disjoint i j hij := by
    have cc : ∀ {e e' : Bool × Bool}, e ≠ e' →
        Disjoint (interior (cornerTile K e)) (interior (cornerTile K e')) := fun h =>
      (cornerTile_disjoint h).mono interior_subset interior_subset
    have cd : ∀ e, Disjoint (interior (cornerTile K e)) (interior diamond) := fun e =>
      (cornerTile_disjoint_interior_diamond e).mono_left interior_subset
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact cd _
        | exact (cd _).symm
        | exact cc (by decide)

/-! ### Optimality and uniqueness -/

/-- Every real lies in one of the two closed half-lines. -/
lemma exists_sgn_nonneg (x : ℝ) : 0 ≤ sgn (decide (0 ≤ x)) * x := by
  by_cases h : 0 ≤ x
  · simp [sgn, h]
  · simp only [sgn, h, decide_false, Bool.false_eq_true, ite_false]; linarith

/-- The pigeonhole step: two of five unit squares have centres in a common closed
quadrant, so the pair lemma applies to them. -/
lemma exists_pair {L : ℝ} {M : Fin 5 → Set Plane} (h : IsPacking L M) :
    K ≤ L ∧ (L = K → ∃ i, M i = diamond) := by
  choose cx cy θ hM using h.isUnitSquare
  obtain ⟨i, j, hij, hq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (decide (0 ≤ cx i), decide (0 ≤ cy i))) (by simp : Fintype.card (Bool × Bool) < _)
  simp only [Prod.mk.injEq] at hq
  have hi := h.subset_board i
  have hj := h.subset_board j
  have hd := h.disjoint i j hij
  rw [hM i] at hi hd
  rw [hM j] at hj hd
  obtain ⟨h1, h2⟩ := pair_bound (decide (0 ≤ cx i), decide (0 ≤ cy i)) hi hj hd
    (exists_sgn_nonneg _) (exists_sgn_nonneg _)
    (by rw [hq.1]; exact exists_sgn_nonneg _) (by rw [hq.2]; exact exists_sgn_nonneg _)
  refine ⟨h1, fun hL => ?_⟩
  rcases h2 hL with h3 | h3
  · exact ⟨j, (hM j).trans h3.2⟩
  · exact ⟨i, (hM i).trans h3.2⟩

/-- **Theorem 7 (ii), optimality.** Five unit squares with disjoint interiors fit in a
square of side `L` only if `L ≥ 2 + 1/√2`. -/
theorem five_squares_optimal {L : ℝ} {M : Fin 5 → Set Plane} (h : IsPacking L M) :
    2 + 1 / √2 ≤ L :=
  (exists_pair h).1

/-- `s(5) = 2 + 1/√2`: the least side of a square that holds five unit squares. -/
theorem isLeast_side_five :
    IsLeast {L : ℝ | ∃ M : Fin 5 → Set Plane, IsPacking L M} (2 + 1 / √2) :=
  ⟨⟨optimalPacking, optimalPacking_isPacking⟩, fun _ ⟨_, h⟩ => five_squares_optimal h⟩

/-- In an optimal packing every tile is one of the five tiles of `optimalPacking`. -/
lemma eq_optimalPacking_tile {M : Fin 5 → Set Plane} (h : IsPacking K M) (k : Fin 5) :
    ∃ i, M k = optimalPacking i := by
  obtain ⟨j, hj⟩ := (exists_pair h).2 rfl
  by_cases hkj : k = j
  · exact ⟨0, by rw [hkj, hj]; rfl⟩
  · -- `M k` avoids the open disk inscribed in the diamond
    have hdia : diamond = tile 0 0 (cos (π / 4)) (sin (π / 4)) := by
      refine (tile_eq_diamond ?_ ?_).symm
      · rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
      · rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
    have hd := h.disjoint k j hkj
    have hk := h.isUnitSquare k
    obtain ⟨cx, cy, θ, hM⟩ := id hk
    rw [hj, hdia, hM] at hd
    have far := far_of_disjoint (cos_sq_add_sin_sq (π / 4)) hd
    obtain ⟨e, he⟩ := (disk_bound_of_far hk (h.subset_board k) (by norm_num : (0 : ℝ) < 1 / 2)
      (by rw [hM]; simpa [unitSquare] using far)).2 K_eq
    obtain ⟨i, hi⟩ := exists_optimalPacking_eq e
    exact ⟨i, he.trans hi.symm⟩

/-- **Theorem 7 (iii), uniqueness.** Up to relabelling, `optimalPacking` is the only
packing of five unit squares in a square of side `2 + 1/√2`. -/
theorem five_squares_unique {M : Fin 5 → Set Plane} (h : IsPacking (2 + 1 / √2) M) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ k, M k = optimalPacking (σ k) := by
  choose f hf using eq_optimalPacking_tile h
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hd := h.disjoint i j hne
    rw [hf i, hf j, hij, ← hf j, disjoint_self] at hd
    obtain ⟨cx, cy, θ, hM⟩ := h.isUnitSquare j
    have := interior_tile_nonempty cx cy (cos θ) (sin θ)
    rw [← unitSquare, ← hM] at this
    exact this.ne_empty hd
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-- The same statement for unlabelled packings: the set of tiles is determined. -/
theorem five_squares_unique_range {M : Fin 5 → Set Plane} (h : IsPacking (2 + 1 / √2) M) :
    Set.range M = Set.range optimalPacking := by
  obtain ⟨σ, hσ⟩ := five_squares_unique h
  rw [funext hσ]
  exact σ.surjective.range_comp optimalPacking

end FiveSquares
