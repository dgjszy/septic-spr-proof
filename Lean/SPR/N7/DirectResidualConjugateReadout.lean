import SPR.N7.DirectResidualWidthRecovery
import SPR.N7.LastWordOrdinaryWidthRoot

/-!
# The actual residual quadratic has no real Cayley root

The same ordinary zero of the cubic width has already been
removed from both factorizations. The remaining physical
quadratic is strictly positive on the real line, so neither
Cayley sheet can contain a zero of the lifted residual pair.
-/

namespace SPR.N7

open Polynomial

/-- The normalized two-sheet factor and the ordinary cubic share
the same positive width scale and the same negative physical root. -/
theorem directResidual_conjugate_from_width {A r T μ a b c σ δ : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hμ : 0 < μ) (hc : 0 < c) (ha : 0 ≤ a)
    (hzero : lastWordWidthCubic a b (-T) = 0)
    (hpos : lastWordCayleyFrequency A r = -T)
    (he : C μ * directResidualWidthShape A (r⁻¹ - r) δ σ =
      C c * (X ^ 3 + C a * X + C b)) :
    0 < δ ∧ σ ^ 2 < 4 * δ := by
  obtain ⟨hfactor, hplus⟩ := lastWordWidthCubic_factor ha hT hzero
  have hshift : r⁻¹ - r - A = T := by unfold lastWordCayleyFrequency at hpos; linarith only [hpos]
  let Q := C δ * (X - C A) ^ 2 + C (σ * (δ - 1)) * (X - C A) + C ((1 + δ) ^ 2 - σ ^ 2)
  have hs : C μ * Q = C c * (X ^ 2 - C T * X + C (T ^ 2 + a)) := by
    apply mul_left_cancel₀ (show X + C T ≠ (0 : ℝ[X]) from (monic_X_add_C _).ne_zero)
    rw [directResidualWidthShape, hshift, hfactor] at he
    calc
      _ = C μ * ((X + C T) * Q) := by ring
      _ = C c * ((X + C T) * (X ^ 2 - C T * X + C (T ^ 2 + a))) := he
      _ = _ := by ring
  have hq (t : ℝ) : 0 < δ * (t - A) ^ 2 + σ * (δ - 1) * (t - A) + (1 + δ) ^ 2 - σ ^ 2 := by
    have he := congrArg (eval t) hs
    simp only [Q, eval_mul, eval_C, eval_sub, eval_X, eval_pow, eval_add] at he
    have h := mul_pos hc (hplus t)
    rw [add_assoc, ← he] at h
    have hp := pos_of_mul_pos_right h hμ.le
    linarith only [hp]
  have hno : ∀ q : ℝ, q ≠ 0 → q ^ 2 + σ * q + δ ≠ 0 := by
    intro q hnq hroot
    have hp := hq (A + q - q⁻¹)
    have hr' := lastWordCayley_quadratic_pair hnq σ δ
    rw [hroot, zero_mul] at hr'
    linarith only [hp, hr']
  have hδ : 0 < δ := by
    have hc₃ : μ * δ = c := by
      have H := congrArg (fun P : ℝ[X] ↦ P.coeff 2) hs
      have hQ₂ : Q.coeff 2 = δ := by
        unfold Q
        simp only [coeff_add, coeff_C_mul, coeff_C, Nat.reduceEqDiff, if_false, add_zero]
        have H₁ : (X - C A : ℝ[X]).coeff 2 = 0 := by norm_num [coeff_X, coeff_C]
        have H₂ : ((X - C A : ℝ[X]) ^ 2).coeff 2 = 1 := by
          have H := ((monic_X_sub_C A).pow 2).coeff_natDegree
          rw [natDegree_pow, natDegree_X_sub_C, Nat.mul_one] at H
          exact H
        rw [H₁, H₂]
        ring
      simp only [coeff_C_mul, hQ₂, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C,
        Nat.reduceEqDiff, if_false, if_true, mul_zero, sub_zero, add_zero, mul_one] at H
      exact H
    exact pos_of_mul_pos_right (hc₃.symm ▸ hc) hμ.le
  refine ⟨hδ, ?_⟩
  by_contra! H
  let D := σ ^ 2 - 4 * δ
  let q := (-σ + Real.sqrt D) / 2
  have hD : 0 ≤ D := sub_nonneg.mpr H
  have hroot : q ^ 2 + σ * q + δ = 0 := by
    unfold q
    have he := Real.sq_sqrt hD
    unfold D at he
    linear_combination he / 4
  have hq₀ : q ≠ 0 := by
    intro he
    rw [he] at hroot
    simp at hroot
    exact hδ.ne' hroot
  exact hno q hq₀ hroot

end SPR.N7
