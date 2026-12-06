import SPR.N7.SinglePoleMotionChart

/-!
# Exact quadratic contact interpolation on the rational chart

The three normalized reference values determine the contact
quadratic and its full leading and linear coefficients. The
same finite readout also applies to the early residual.
-/

namespace SPR.N7

open Polynomial

/-- A quadratic's two high coefficients are determined by its
actual values at zero, the first pole, and one. -/
theorem squarePrice_quadratic_coeffs {R : ℝ[X]} (hR : R.natDegree ≤ 2)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    R.coeff 2 = ((1 - t) * R.eval 0 + t * R.eval 1 - R.eval t) / (t * (1 - t)) ∧
      R.coeff 1 = R.eval 1 - R.eval 0 - R.coeff 2 := by
  have ha := motionQuadratic_eval hR (0 : ℝ)
  have hb := motionQuadratic_eval hR (1 : ℝ)
  have hc := motionQuadratic_eval hR t
  norm_num at ha hb
  refine ⟨?_, by linarith only [ha, hb]⟩
  apply (eq_div_iff (mul_pos ht (sub_pos.mpr ht₁)).ne').mpr
  linear_combination hc - t * hb - (1 - t) * ha

/-- The normalized contact values recover the affine function of
the exterior contact in each ordinary coefficient. -/
theorem squarePrice_contact_coeffs {G : ℝ[X]} (hG : G.natDegree ≤ 2)
    {t E P Q : ℝ} (ht : 0 < t) (ht₁ : t < 1) (h₀ : G.eval 0 = E * P)
    (htV : G.eval t = (E - t) * Q) (h₁ : G.eval 1 = E - 1) :
    let k₂ := (t + (1 - t) * P - Q) / (t * (1 - t))
    let k₁ := 1 - P - k₂
    let A := P - t * k₂
    let B := k₁ + (1 + t) * k₂
    G.coeff 0 = E * P ∧ G.coeff 1 = E * k₁ - A ∧ G.coeff 2 = E * k₂ - B := by
  let d := t * (1 - t)
  let k₂ := (t + (1 - t) * P - Q) / d
  let k₁ := 1 - P - k₂
  let A := P - t * k₂
  let B := k₁ + (1 + t) * k₂
  obtain ⟨hG₂, hG₁⟩ := squarePrice_quadratic_coeffs hG ht ht₁
  rw [h₀, htV, h₁] at hG₂
  rw [h₀, h₁] at hG₁
  have hd : 0 < d := mul_pos ht (sub_pos.mpr ht₁)
  have hk₂ : k₂ * d = t + (1 - t) * P - Q := div_mul_cancel₀ _ hd.ne'
  have hG₂' : G.coeff 2 = E * k₂ - B := by
    have he := (eq_div_iff hd.ne').mp hG₂
    change G.coeff 2 * d = (1 - t) * (E * P) + t * (E - 1) - (E - t) * Q at he
    apply mul_right_cancel₀ hd.ne'
    unfold B k₁
    change G.coeff 2 * (t * (1 - t)) = _ at he ⊢
    change k₂ * (t * (1 - t)) = _ at hk₂
    linear_combination he - (E - t) * hk₂
  have hG₁' : G.coeff 1 = E * k₁ - A := by
    rw [hG₁, hG₂']
    unfold k₁ A B
    unfold k₁
    ring
  change G.coeff 0 = E * P ∧ G.coeff 1 = E * k₁ - A ∧ G.coeff 2 = E * k₂ - B
  exact ⟨by rwa [coeff_zero_eq_eval_zero], hG₁', hG₂'⟩

end SPR.N7
