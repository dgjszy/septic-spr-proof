import Mathlib.Tactic

/-!
# The exact rational amplitude window of the real-square face

When the last reference pole is one, the two ordinary positive
degrees of the early residual constrain its first positive
reading. The same strict mixed price gives the other side of
the amplitude window.
-/

namespace SPR.N7

/-- The early residual and the mixed price give the open
window for the rational amplitude coordinates. -/
theorem squarePrice_amplitude_window {t p q x i₀ i₁ i₂ : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hp : 0 < p) (hp₁ : p < 1)
    (hq : 0 < q) (hq₁ : q < 1) (hx : 0 < x) (hx₁ : x < 1)
    (hi₀ : 0 < i₀) (hi₁ : 0 ≤ i₁)
    (hone : i₀ + i₁ + i₂ = 1)
    (hfirst : i₀ + i₁ * t + i₂ * t ^ 2 = t ^ 2 * (1 - x) ^ 2 / q ^ 4)
    (hprice : p * x + (1 - x) / q < 1) :
    p < 1 / (1 + q) ∧ (1 - q) / (1 - p * q) < x ∧ x < 1 - q ^ 2 := by
  have htt : t ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ ht.le zero_le_one).mpr ht₁
  have htm : 0 ≤ t - t ^ 2 := by
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁.le)]
  have hI : t ^ 2 < i₀ + i₁ * t + i₂ * t ^ 2 := by
    have hsum := congrArg (fun y : ℝ ↦ y * t ^ 2) hone
    nlinarith only [hsum, mul_pos hi₀ (sub_pos.mpr htt), mul_nonneg hi₁ htm]
  rw [hfirst] at hI
  have hsq : (q ^ 2) ^ 2 < (1 - x) ^ 2 := by
    have hv := (lt_div_iff₀ (pow_pos hq 4)).mp hI
    apply (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos ht)).mp
    simpa only [← pow_mul, Nat.reduceMul] using hv
  have hUpper : x < 1 - q ^ 2 := by
    have h := (sq_lt_sq₀ (sq_nonneg q) (sub_nonneg.mpr hx₁.le)).mp hsq
    linarith only [h]
  have hpq : p * q < 1 := (mul_lt_mul_of_pos_right hp₁ hq).trans_le (by linarith only [hq₁])
  have hden := sub_pos.mpr hpq
  have hLower : (1 - q) / (1 - p * q) < x := by
    apply (div_lt_iff₀ hden).mpr
    have h := mul_lt_mul_of_pos_right hprice hq
    rw [add_mul, div_mul_cancel₀ _ hq.ne', one_mul] at h
    nlinarith only [h]
  have hp' : p < 1 / (1 + q) := by
    apply (lt_div_iff₀ (add_pos zero_lt_one hq)).mpr
    have h := mul_lt_mul_of_pos_right (hLower.trans hUpper) hden
    rw [div_mul_cancel₀ _ hden.ne'] at h
    have he : (1 - q ^ 2) * (1 - p * q) - (1 - q) =
        q * (1 - q) * (1 - p * (1 + q)) := by ring
    have hr := sub_pos.mpr h
    rw [he] at hr
    exact sub_pos.mp (pos_of_mul_pos_right hr (mul_nonneg hq.le (sub_nonneg.mpr hq₁.le)))
  exact ⟨hp', hLower, hUpper⟩

end SPR.N7
