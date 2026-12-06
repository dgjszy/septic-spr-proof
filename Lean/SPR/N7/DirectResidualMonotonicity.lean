import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# The three residual factors give one decreasing positive function

The rational function uses the common affine denominator.
The physical derivative of the even width at its true
endpoint is zero. This implies a negative derivative there
and on the whole preceding half-line.
-/

namespace SPR.N7

open Set

/-- The common affine denominator of the transformed three factors. -/
noncomputable def directResidualJ (A₂ A₃ t : ℝ) : ℝ := 1 + A₂ + A₃ * t

/-- The rational function of all three transformed factors. -/
noncomputable def directResidualG (A₁ A₂ A₃ t : ℝ) : ℝ :=
  -t + (t - A₁ - A₃) / directResidualJ A₂ A₃ t

/-- Its derivative with the same exact affine denominator. -/
noncomputable def directResidualG' (A₁ A₂ A₃ t : ℝ) : ℝ :=
  -1 + (1 + A₂ + A₃ * (A₁ + A₃)) / (directResidualJ A₂ A₃ t) ^ 2

/-- Exact differentiation on the common affine domain. -/
theorem directResidualG_hasDerivAt {A₁ A₂ A₃ t : ℝ} (hJ : directResidualJ A₂ A₃ t ≠ 0) :
    HasDerivAt (directResidualG A₁ A₂ A₃) (directResidualG' A₁ A₂ A₃ t) t := by
  have hJ' : HasDerivAt (directResidualJ A₂ A₃) A₃ t := by
    unfold directResidualJ
    simpa only [zero_add, mul_one] using
      (hasDerivAt_const t (1 + A₂)).add ((hasDerivAt_id t).const_mul A₃)
  have hN : HasDerivAt (fun x : ℝ ↦ x - A₁ - A₃) 1 t := by
    simpa only [sub_zero] using
      ((hasDerivAt_id t).sub (hasDerivAt_const t A₁)).sub (hasDerivAt_const t A₃)
  have h := (hasDerivAt_id t).neg.add (hN.div hJ' hJ)
  unfold directResidualG directResidualG'
  convert h using 1
  congr 1
  unfold directResidualJ
  ring

/-- The stationary endpoint width forces the exact derivative
sign using positivity of the same positive-width factor. -/
theorem directResidualG_endpoint_deriv_neg {A₁ A₂ A₃ T : ℝ}
    (hT : 0 ≤ T) (hA₃ : A₃ < 0) (hJ : 0 < directResidualJ A₂ A₃ T)
    (hG : 0 < directResidualG A₁ A₂ A₃ T)
    (hpos : 0 < 1 - T * directResidualG A₁ A₂ A₃ T - (directResidualG A₁ A₂ A₃ T) ^ 2)
    (he : (T + 2 * directResidualG A₁ A₂ A₃ T) * directResidualG' A₁ A₂ A₃ T =
      2 * (A₃ / directResidualJ A₂ A₃ T) *
        (1 - T * directResidualG A₁ A₂ A₃ T - (directResidualG A₁ A₂ A₃ T) ^ 2) -
        directResidualG A₁ A₂ A₃ T) :
    directResidualG' A₁ A₂ A₃ T < 0 := by
  have hcoef : 0 < T + 2 * directResidualG A₁ A₂ A₃ T :=
    add_pos_of_nonneg_of_pos hT (mul_pos (by norm_num) hG)
  have hR := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) (div_neg_of_neg_of_pos hA₃ hJ)) hpos
  have hneg := sub_neg.mpr (hR.trans hG)
  rw [← he] at hneg
  exact neg_of_mul_neg_right hneg hcoef.le

/-- The derivative sign at the physical endpoint gives strict
decrease and positivity on the entire physical half-line. -/
theorem directResidualG_decreasing {A₁ A₂ A₃ T : ℝ}
    (hA₃ : A₃ < 0) (hJ : 0 < directResidualJ A₂ A₃ T)
    (hG : 0 < directResidualG A₁ A₂ A₃ T)
    (hderiv : directResidualG' A₁ A₂ A₃ T < 0) :
    StrictAntiOn (directResidualG A₁ A₂ A₃) (Iic T) ∧
      ∀ t ≤ T, 0 < directResidualG A₁ A₂ A₃ t := by
  have hj {t : ℝ} (ht : t ≤ T) : directResidualJ A₂ A₃ T ≤ directResidualJ A₂ A₃ t := by
    have h := mul_le_mul_of_nonpos_left ht hA₃.le
    unfold directResidualJ
    linarith only [h]
  have hneg {t : ℝ} (ht : t ≤ T) : directResidualG' A₁ A₂ A₃ t < 0 := by
    let lambda0 := 1 + A₂ + A₃ * (A₁ + A₃)
    have hJt := hJ.trans_le (hj ht)
    by_cases hlambda : lambda0 ≤ 0
    · have hh := div_nonpos_of_nonpos_of_nonneg hlambda (sq_nonneg (directResidualJ A₂ A₃ t))
      unfold directResidualG'
      linarith only [hh]
    · have hJ₂ := (sq_le_sq₀ hJ.le hJt.le).mpr (hj ht)
      have h := div_le_div_of_nonneg_left (lt_of_not_ge hlambda).le
        (sq_pos_of_pos hJ) hJ₂
      unfold directResidualG' at hderiv ⊢
      linarith only [h, hderiv]
  have hmono : StrictAntiOn (directResidualG A₁ A₂ A₃) (Iic T) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic T)
    · intro t ht
      exact (directResidualG_hasDerivAt (hJ.trans_le (hj ht)).ne').continuousAt.continuousWithinAt
    · intro t ht
      have htmem : t ∈ Iic T := interior_subset ht
      have ht' : t ≤ T := htmem
      rw [(directResidualG_hasDerivAt (hJ.trans_le (hj ht')).ne').deriv]
      exact hneg ht'
  exact ⟨hmono, fun t ht ↦ hG.trans_le (hmono.antitoneOn ht self_mem_Iic ht)⟩

end SPR.N7
