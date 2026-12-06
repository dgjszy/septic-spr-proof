import SPR.N7.ZeroWidthProjectiveCoeffs
import SPR.N7.ZeroWidthTaylor

/-!
# The exact Taylor factors of the zero-width square

The three transformed early values are (a^2,d^2,1).
Together with the contact values at zero and one this gives
the Taylor coefficients used by the physical width budgets.
-/

namespace SPR.N7

open Polynomial

/-- The early quadratic is exactly its three transformed
readings, with the same physical nonnegative linear coefficient. -/
theorem zeroWidth_early_transform {t p q x : ℝ} {I : ℝ[X]}
    (ht : 0 < t) (ht₁ : t < 1) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hx₁ : x < 1)
    (hI : I.natDegree ≤ 2) (hI₁ : 0 ≤ I.coeff 1)
    (hI₀ : I.eval 0 = t ^ 2 * x ^ 2 * p ^ 4 / (1 - t) ^ 2)
    (hIt : I.eval t = t ^ 2 * (1 - x) ^ 2 / q ^ 4)
    (hIv : I.eval 1 = 1) :
    let B := (1 - t) / t
    let a := p ^ 2 * x
    let d := (1 - x) / q ^ 2
    let k := (d ^ 2 - 1 - a ^ 2) / (2 * a ^ 2)
    let j := ((a ^ 2)⁻¹ - k ^ 2) / 2
    zeroWidthProjectiveQuadratic B I = C (a ^ 2) * zeroWidthEarly k j ∧ B⁻¹ ≤ k := by
  let B := (1 - t) / t
  let a := p ^ 2 * x
  let d := (1 - x) / q ^ 2
  let k := (d ^ 2 - 1 - a ^ 2) / (2 * a ^ 2)
  let j := ((a ^ 2)⁻¹ - k ^ 2) / 2
  let P := zeroWidthProjectiveQuadratic B I
  have hB : 0 < B := div_pos (sub_pos.mpr ht₁) ht
  have ha : 0 < a := mul_pos (sq_pos_of_pos hp) hx
  have hBt : B * t = 1 - t := div_mul_cancel₀ _ ht.ne'
  have hJ : 0 < 1 + B := add_pos_of_pos_of_nonneg zero_lt_one hB.le
  have ht' : 1 / (1 + B) = t := by
    apply (div_eq_iff hJ.ne').mpr
    linear_combination -hBt
  obtain ⟨hd, hP₀, hP₁, hP₂⟩ := zeroWidthProjectiveQuadratic_coeffs hB hI
  rw [hIv] at hP₂
  have h0 : P.coeff 0 = a ^ 2 := by
    rw [show P.coeff 0 = _ from hP₀, hI₀]
    unfold B a
    field_simp [ht.ne', (sub_pos.mpr ht₁).ne'] <;> ring
  have hv : P.eval 1 = d ^ 2 := by
    unfold P
    rw [zeroWidthProjectiveQuadratic_eval hB (by norm_num : (0 : ℝ) ≤ 1) hI, ht', hIt]
    unfold d B
    field_simp [ht.ne', hq.ne'] <;> ring
  have h1 : P.coeff 1 = 2 * a ^ 2 * k := by
    have h := motionQuadratic_eval hd 1
    change P.eval 1 = P.coeff 2 * 1 ^ 2 + P.coeff 1 * 1 + P.coeff 0 at h
    rw [hv, h0, show P.coeff 2 = 1 from hP₂] at h
    unfold k
    field_simp [ha.ne']
    linarith only [h]
  have h2 : a ^ 2 * (k ^ 2 + 2 * j) = 1 := by
    unfold j
    field_simp [ha.ne']
    ring
  change P = C (a ^ 2) * zeroWidthEarly k j ∧ B⁻¹ ≤ k
  refine ⟨?_, ?_⟩
  · apply Polynomial.funext
    intro z
    rw [motionQuadratic_eval hd, h0, h1, show P.coeff 2 = 1 from hP₂]
    simp only [zeroWidthEarly, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X]
    linear_combination -z ^ 2 * h2
  · have hC : 0 ≤ B * I.coeff 1 := mul_nonneg hB.le hI₁
    have h0' : a ^ 2 = B ^ 2 * I.coeff 0 := by
      rw [coeff_zero_eq_eval_zero, ← hP₀]
      exact h0.symm
    have hbInv : B⁻¹ * B = 1 := inv_mul_cancel₀ hB.ne'
    have hlin : 2 * a ^ 2 * (k - B⁻¹) = B * I.coeff 1 := by
      change P.coeff 1 = _ at hP₁
      rw [h1] at hP₁
      rw [h0'] at hP₁ ⊢
      linear_combination hP₁ - 2 * B * I.coeff 0 * hbInv
    rw [← hlin] at hC
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hC (mul_pos (by norm_num) (sq_pos_of_pos ha)))

/-- The exact top, constant and value-one terms of the
transformed contact quadratic at the same exterior location. -/
theorem zeroWidth_contact_transform {t E P Q : ℝ} {G : ℝ[X]}
    (ht : 0 < t) (ht₁ : t < 1) (hE : 1 < E) (hP : 0 < P) (hG : G.natDegree ≤ 2)
    (h₀ : G.eval 0 = E / P) (htG : G.eval t = (E - t) * Q) (h₁ : G.eval 1 = E - 1) :
    let B := (1 - t) / t
    let C₀ := B * E / (E - 1)
    let F := C ((E - 1)⁻¹) * zeroWidthProjectiveQuadratic B G
    let A₁ := -F.coeff 1 / (B * C₀ / P)
    F = C (B * C₀ / P) * zeroWidthContact A₁ (P / (B * C₀)) ∧
      F.eval 1 = (1 + B) * (1 + C₀) * Q := by
  let B := (1 - t) / t
  let C₀ := B * E / (E - 1)
  let F := C ((E - 1)⁻¹) * zeroWidthProjectiveQuadratic B G
  let A₁ := -F.coeff 1 / (B * C₀ / P)
  have hB : 0 < B := div_pos (sub_pos.mpr ht₁) ht
  have he : 0 < E := zero_lt_one.trans hE
  have he' : 0 < E - 1 := sub_pos.mpr hE
  have hC : 0 < C₀ := div_pos (mul_pos hB he) he'
  have hJ : 0 < 1 + B := add_pos_of_pos_of_nonneg zero_lt_one hB.le
  have hBt : B * t = 1 - t := div_mul_cancel₀ _ ht.ne'
  have ht' : 1 / (1 + B) = t := by
    apply (div_eq_iff hJ.ne').mpr
    linear_combination -hBt
  obtain ⟨hd, hG₀, _, hG₂⟩ := zeroWidthProjectiveQuadratic_coeffs hB hG
  have hFd : F.natDegree ≤ 2 := by
    unfold F
    exact (natDegree_C_mul_le ..).trans hd
  have hF₀ : F.coeff 0 = B * C₀ / P := by
    unfold F
    rw [coeff_C_mul, hG₀, h₀]
    unfold C₀
    ring
  have hF₂ : F.coeff 2 = 1 := by
    unfold F
    rw [coeff_C_mul, hG₂, h₁, inv_mul_cancel₀ he'.ne']
  have hg : 0 < B * C₀ / P := div_pos (mul_pos hB hC) hP
  change F = C (B * C₀ / P) * zeroWidthContact A₁ (P / (B * C₀)) ∧
    F.eval 1 = (1 + B) * (1 + C₀) * Q
  refine ⟨?_, ?_⟩
  · apply Polynomial.funext
    intro s
    rw [motionQuadratic_eval hFd, hF₀, hF₂]
    simp only [zeroWidthContact, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_one]
    unfold A₁
    field_simp [hB.ne', hC.ne', hP.ne', hg.ne']
    ring
  · unfold F
    rw [eval_mul, eval_C, zeroWidthProjectiveQuadratic_eval hB (by norm_num : (0 : ℝ) ≤ 1) hG,
      ht', htG]
    have hgap : (1 + B) * (E - t) = (E - 1) * (1 + C₀) := by
      have hC' : (E - 1) * C₀ = B * E := mul_div_cancel₀ _ he'.ne'
      rw [mul_add, mul_one, hC']
      linear_combination -hBt
    calc
      _ = (E - 1)⁻¹ * (1 + B) * ((1 + B) * (E - t)) * Q := by ring
      _ = _ := by
        rw [hgap]
        field_simp [he'.ne']

end SPR.N7
