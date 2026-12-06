import Mathlib.Tactic

/-!
# The half-distance condition in the two reciprocal contact gaps

The two positive reciprocal gaps retain their exact order.
The original half-distance bound becomes the quadratic cap
on their sum used by the affine elimination.
-/

namespace SPR.N7

/-- The physical half-distance gives the exact inequality
between the two reciprocal negative contact positions. -/
theorem zeroWidth_halfDistance_reciprocals {t E : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hE : 1 < E) (hhalf : 2 * t ≤ E) :
    let b := t / (1 - t)
    let c := b * (E - 1) / E
    0 < c ∧ c < b ∧ 3 * (b - c) ≤ b + c + 2 := by
  let b := t / (1 - t)
  let c := b * (E - 1) / E
  have hE₀ : 0 < E := zero_lt_one.trans hE
  have hβ := sub_pos.mpr ht₁
  have hb : 0 < b := div_pos ht hβ
  have hc : 0 < c := div_pos (mul_pos hb (sub_pos.mpr hE)) hE₀
  have hcb : c < b := by
    apply (div_lt_iff₀ hE₀).mpr
    nlinarith only [hb]
  have he : (1 - b + 2 * c) * ((1 - t) * E) = E - 2 * t := by
    unfold c b
    field_simp [hβ.ne', hE₀.ne']
    ring
  have hc' : 0 ≤ 1 - b + 2 * c := by
    apply nonneg_of_mul_nonneg_left _ (mul_pos hβ hE₀)
    rw [he]
    exact sub_nonneg.mpr hhalf
  exact ⟨hc, hcb, by linarith only [hc']⟩

/-- Squaring the positive half-distance inequality gives the
reciprocal-sum cap after substituting its exact product. -/
theorem zeroWidth_reciprocal_cap {b c S W η : ℝ}
    (hc : 0 < c) (hcb : c < b) (hS : S = b + c) (hL : b * c = W - η * S)
    (hhalf : 3 * (b - c) ≤ S + 2) :
    2 * S ^ 2 + (9 * η - 1) * S - 1 - 9 * W ≤ 0 := by
  have hnonneg : 0 ≤ 3 * (b - c) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hcb.le)
  have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans hhalf)).mpr hhalf
  have he : (b - c) ^ 2 = S ^ 2 - 4 * (W - η * S) := by rw [← hL, hS]; ring
  rw [mul_pow, he] at hsq
  nlinarith only [hsq]

end SPR.N7
