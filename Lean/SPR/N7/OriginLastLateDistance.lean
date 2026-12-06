import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The same upper charges bound the distance from the late root

The two contact costs give a scalar rational inequality. Its exact
quadratic bound and the two true early factors imply a short gap to
the actual final root.
-/

namespace SPR.N7

/-- The strict compensated two-contact comparison bounds the same fee product. -/
theorem originLast_late_product_bound {g B τ : ℝ}
    (hg : 0 < g) (hτ : 0 < τ)
    (h : g / (g + τ) + (B + 1 / 2) * τ < 1 / 2) :
    g * (B + 1 / 2) < 3 / 2 - √(2 : ℝ) := by
  let u := g / (g + τ)
  have hden := add_pos hg hτ
  have hu : 0 < u := div_pos hg hden
  have hu₁ : u < 1 := (div_lt_one hden).mpr (lt_add_of_pos_right g hτ)
  have he : (1 - u) * g = u * τ := by
    unfold u
    field_simp [hden.ne']
    ring
  have hprod : u * ((B + 1 / 2) * τ) < u * (1 / 2 - u) :=
    mul_lt_mul_of_pos_left (by change u + _ < _ at h; linarith only [h]) hu
  have hP : g * (B + 1 / 2) < u * (1 / 2 - u) / (1 - u) := by
    apply (lt_div_iff₀ (sub_pos.mpr hu₁)).mpr
    linear_combination hprod + (B + 1 / 2) * he
  apply hP.trans_le
  apply (div_le_iff₀ (sub_pos.mpr hu₁)).mpr
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [sq_nonneg (u - (1 - √(2 : ℝ) / 2)), hs]

/-- At the same final root cutoff the late-distance ratio is strictly
bounded by the two genuine early factor readings. -/
theorem originLast_late_product_of_factors {D E F Y Z S : ℝ}
    (hD : 0 < D) (hDE : D < E) (hEF : E < F) (hY : 0 < Y) (hYS : Y < S)
    (hZ : 0 < Z) (he : Y * Z * F = D * E * S) :
    (F - D) / (2 * (F + D)) <
      (Z * (F - D) / (D * (F + Z))) * ((F - E) / E + 1 / 2) := by
  have hE := hD.trans hDE
  have hF := hE.trans hEF
  have hS := hY.trans hYS
  have hFD := sub_pos.mpr (hDE.trans hEF)
  have hden : 0 < Y * F ^ 2 + D * E * S := by positivity
  have hG : Z * (F - D) / (D * (F + Z)) = E * S * (F - D) / (Y * F ^ 2 + D * E * S) := by
    apply (div_eq_div_iff (by positivity : (D * (F + Z)) ≠ 0) hden.ne').mpr
    linear_combination (F - D) * F * he
  rw [hG]
  have hprod : E * S * (F - D) / (Y * F ^ 2 + D * E * S) * ((F - E) / E + 1 / 2) =
      S * (F - D) * (F - E / 2) / (Y * F ^ 2 + D * E * S) := by
    field_simp [hE.ne', hden.ne']
    ring
  rw [hprod]
  apply (div_lt_div_iff₀ (by positivity) hden).mpr
  have hgap : Y * F ^ 2 + D * E * S < 2 * (F + D) * S * (F - E / 2) := by
    have hfst := mul_pos (sub_pos.mpr hYS) (sq_pos_of_pos hF)
    have hsec := mul_pos hS (mul_pos (sub_pos.mpr hEF) (show 0 < F + 2 * D by positivity))
    linarith only [hfst, hsec]
  have h := mul_lt_mul_of_pos_left hgap hFD
  linear_combination h

/-- A common short-distance product below the scalar upper bound
forces the precise square-root separation. -/
theorem originLast_late_distance_of_product {D F g B : ℝ}
    (hD : 0 < D) (hDF : D < F)
    (hL : (F - D) / (2 * (F + D)) < g * (B + 1 / 2))
    (hR : g * (B + 1 / 2) < 3 / 2 - √(2 : ℝ)) :
    F - D < (√(2 : ℝ) - 1) * D := by
  have hF := hD.trans hDF
  have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (F + D))).mp (hL.trans hR)
  have h₂ : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hS : 1 < √(2 : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hp : 0 < (√(2 : ℝ) - 1) * (√(2 : ℝ) * D - F) := by
    nlinarith only [h, congrArg (fun x : ℝ ↦ x * D) h₂]
  have hp' := pos_of_mul_pos_right hp (sub_nonneg.mpr hS.le)
  linarith only [hp']

end SPR.N7

namespace SPR.N7

/-- The physical endpoint lies beyond the genuine last contact.
Moving the cutoff down to that same contact decreases both factors
of the compensated product, giving the sharp true gap. -/
theorem originLast_late_gap_of_compensated_product {D E F Y Z S T τ : ℝ}
    (hD : 0 < D) (hDE : D < E) (hEF : E < F) (hY : 0 < Y) (hYS : Y < S)
    (hZ : 0 < Z) (hFT : F ≤ T) (hτ : 0 < τ) (he : Y * Z * F = D * E * S)
    (hcomp :
      let g := Z * (T - D) / (D * (T + Z))
      let B := (T - E) / E
      g / (g + τ) + (B + 1 / 2) * τ < 1 / 2) :
    F - D < (√(2 : ℝ) - 1) * D := by
  let g := Z * (T - D) / (D * (T + Z))
  let B := (T - E) / E
  let gf := Z * (F - D) / (D * (F + Z))
  let Bf := (F - E) / E
  have hE := hD.trans hDE
  have hF := hE.trans hEF
  have hT := hF.trans_le hFT
  have hTf := (hDE.trans hEF).trans_le hFT
  have hg : 0 < g := div_pos (mul_pos hZ (sub_pos.mpr hTf)) (by positivity)
  have hgf : 0 < gf := div_pos
    (mul_pos hZ (sub_pos.mpr (hDE.trans hEF))) (by positivity)
  have hBf : 0 ≤ Bf := (div_pos (sub_pos.mpr hEF) hE).le
  have hBg : Bf ≤ B := div_le_div_of_nonneg_right (sub_le_sub_right hFT E) hE.le
  have hgl : gf ≤ g := by
    apply (div_le_div_iff₀ (show 0 < D * (F + Z) by positivity)
      (show 0 < D * (T + Z) by positivity)).mpr
    have hp := mul_nonneg (mul_nonneg hZ.le hD.le)
      (mul_nonneg (sub_nonneg.mpr hFT) (add_pos hD hZ).le)
    linear_combination hp
  have hl := originLast_late_product_of_factors hD hDE hEF hY hYS hZ he
  have hu := originLast_late_product_bound hg hτ hcomp
  apply originLast_late_distance_of_product hD (hDE.trans hEF) ?_ hu
  exact hl.trans_le (mul_le_mul hgl (add_le_add_left hBg (1 / 2)) (add_nonneg hBf (by norm_num)) hg.le)

end SPR.N7
