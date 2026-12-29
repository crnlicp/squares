import FiveSquares.DistanceBound

/-!
# The key inequality of the paper (Proposition 4)

With `u = cos θ + sin θ`, `t = cos ω + sin ω` and `W x = |cos x| + |sin x|`, the paper proves

  `G r θ ω = u + (2 r + W (ω - θ)) / t ≥ 2 + √2 r`

for `0 < r < 4 - 2√2` by concavity, and suspects that the cutoff on `r` is an artefact.
It is. The inscribed square gives `u · W (ω - θ) ≥ t`, and then

  `2 r + W (ω - θ) ≥ √2 r t + t / u ≥ (2 + √2 r - u) t`,

using `t ≤ √2` and `u + 1/u ≥ 2`. This holds for every `r > 0`. The main theorem does not
use this file, which is here to cover the paper's own route.
-/

open Real

namespace FiveSquares

/-- The width function `W t = |cos t| + |sin t|`. -/
noncomputable def W (t : ℝ) : ℝ := |cos t| + |sin t|

/-- The function `G_r` of the paper, equation (4). -/
noncomputable def G (r θ ω : ℝ) : ℝ :=
  (cos θ + sin θ) + (2 * r + W (ω - θ)) / (cos ω + sin ω)

lemma cos_add_sin_le (t : ℝ) : cos t + sin t ≤ √2 := by
  apply le_sqrt_of_sq_le
  nlinarith [sq_nonneg (cos t - sin t), sin_sq_add_cos_sq t]

lemma one_le_cos_add_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 1 ≤ cos t + sin t := by
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have := one_le_span (cos_sq_add_sin_sq t)
  rwa [abs_of_nonneg hc, abs_of_nonneg hs] at this

/-- The inscribed square in terms of widths: `t ≤ u · W (ω - θ)`. -/
lemma le_mul_W {θ : ℝ} (hc : 0 ≤ cos θ) (hs : 0 ≤ sin θ) (ω : ℝ) :
    cos ω + sin ω ≤ (cos θ + sin θ) * W (ω - θ) := by
  have e : cos ω + sin ω
      = cos (ω - θ) * (cos θ + sin θ) + sin (ω - θ) * (cos θ - sin θ) := by
    have h1 : cos ω = cos (ω - θ + θ) := by ring_nf
    have h2 : sin ω = sin (ω - θ + θ) := by ring_nf
    rw [h1, h2, cos_add, sin_add]
    ring
  have b : |cos θ - sin θ| ≤ cos θ + sin θ := by rw [abs_le]; constructor <;> linarith
  have b1 : cos (ω - θ) * (cos θ + sin θ) ≤ |cos (ω - θ)| * (cos θ + sin θ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have b2 : sin (ω - θ) * (cos θ - sin θ) ≤ |sin (ω - θ)| * (cos θ + sin θ) := by
    calc _ ≤ |sin (ω - θ) * (cos θ - sin θ)| := le_abs_self _
      _ = |sin (ω - θ)| * |cos θ - sin θ| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left b (abs_nonneg _)
  rw [e, W]
  linarith

/-- **Proposition 4** for every `r > 0`: `G r θ ω ≥ 2 + √2 r`, with equality exactly at
`(θ, ω) = (0, π/4)`. -/
theorem key_inequality {r θ ω : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hθ' : θ ≤ π / 4)
    (hω : 0 ≤ ω) (hω' : ω < π / 2) :
    2 + √2 * r ≤ G r θ ω ∧ (G r θ ω = 2 + √2 * r ↔ θ = 0 ∧ ω = π / 4) := by
  have hpi := pi_pos
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ (by linarith)
  have hu1 := one_le_cos_add_sin hθ (by linarith : θ ≤ π / 2)
  have ht1 := one_le_cos_add_sin hω hω'.le
  have ht2 := cos_add_sin_le ω
  have hW := le_mul_W hc hs ω
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hG : G r θ ω = (cos θ + sin θ) + (2 * r + W (ω - θ)) / (cos ω + sin ω) := rfl
  set u := cos θ + sin θ with hu
  set t := cos ω + sin ω with ht
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hiu := two_le_add_inv hu0
  -- the two halves of the estimate
  have p1 : √2 * r ≤ 2 * r / t := by
    rw [le_div_iff₀ ht0]
    nlinarith [mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ √2 * r)]
  have p2 : 1 / u ≤ W (ω - θ) / t := by
    rw [div_le_div_iff₀ hu0 ht0]; linarith
  have hG' : G r θ ω = u + 2 * r / t + W (ω - θ) / t := by rw [hG, add_div]; ring
  refine ⟨by linarith, fun hE => ?_, ?_⟩
  · have hu' : u = 1 := eq_one_of_add_inv_le hu0 (by linarith)
    have q1 : 2 * r / t = √2 * r := by linarith
    have ht' : t = √2 := by
      rw [div_eq_iff ht0.ne'] at q1
      have : √2 * t = 2 := by
        apply mul_left_cancel₀ hr.ne'
        linarith
      nlinarith
    constructor
    · -- `cos θ + sin θ = 1` gives `sin θ * cos θ = 0`
      have hcs : cos θ * sin θ = 0 := by nlinarith [sin_sq_add_cos_sq θ]
      have hcpos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hs' : sin θ = 0 := (mul_eq_zero.mp hcs).resolve_left hcpos.ne'
      by_contra hne
      exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ (Ne.symm hne)) (by linarith)).ne' hs'
    · -- `cos ω + sin ω = √2` gives `cos ω = cos (π/4)`
      have hd : (cos ω - sin ω) ^ 2 = 0 := by
        have h3 : t ^ 2 = 2 := by rw [ht', h2]
        rw [ht] at h3
        nlinarith [sin_sq_add_cos_sq ω]
      have hd' : cos ω - sin ω = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hd
      have hcos : cos ω = cos (π / 4) := by rw [cos_pi_div_four]; linarith
      exact injOn_cos ⟨hω, by linarith⟩ ⟨by linarith, by linarith⟩ hcos
  · rintro ⟨rfl, rfl⟩
    have e1 : u = 1 := by rw [hu]; simp
    have e2 : t = √2 := by rw [ht, cos_pi_div_four, sin_pi_div_four]; ring
    have e3 : W (π / 4 - 0) = √2 := by
      rw [W, sub_zero, cos_pi_div_four, sin_pi_div_four, abs_of_pos (by positivity)]; ring
    rw [hG', e1, e2, e3, div_self hs0.ne']
    have : 2 * r / √2 = √2 * r := by rw [div_eq_iff hs0.ne']; linear_combination (-r) * h2
    linarith

end FiveSquares
