import SPR.N7.DirectLastHighOriginContact
import SPR.N7.DirectLastFlatHeadGeometry
import SPR.N7.DirectLastFirstPoleReadout

/-!
# The high-origin contradiction on the actual original cubic spectrum

The normalized ordinary width, the six original signed factors,
and the exact physical first height jointly exclude the higher
origin interval on the small-product cubic branch.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The original small-product cubic spectrum has origin square below a third. -/
theorem DirectLastCayleyData.origin_square_lt_third {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q} (D : DirectLastCayleyData N)
    (hP : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
      lastWordCayleyCoordinate N.center (Q.p 1 / N.scale) < 13 / 2) :
    (lastWordCayleyCoordinate N.center 0) ^ 2 < 1 / 3 := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let r := lastWordCayleyCoordinate A (-D.T)
  let p (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
  let u (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
  let q := lastWordCayleyCoordinate A (Q.x 0 / N.scale)
  let M := (1 + N.amp) ^ 2 * p 0 * p 1 * p 2 * r
  change h ^ 2 < 1 / 3
  by_contra! hh₂
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hh₁ : h < 1 := directLast_origin_lt_one N.center_pos
  have hr : 0 < r := lastWordCayleyCoordinate_pos _ _
  have hrh : r < h := lastWordCayleyCoordinate_strictMono A (neg_lt_zero.mpr D.T_pos)
  have hA : A = directPhysicalEndpoint h := directLast_endpoint_readout _
  have hAh : A * h = 1 - h ^ 2 := by
    rw [hA]
    unfold directPhysicalEndpoint
    rw [sub_mul, inv_mul_cancel₀ hh.ne', pow_two]
  have hp (i : Fin 3) : 0 < Q.p i / N.scale :=
    div_pos (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))) N.scale_pos
  have hG (i : Fin 3) : h < p i ∧ 0 < u i ∧ u i < h⁻¹ ∧ u i = directCayley h (p i) :=
    let g := directLast_flat_pole_geometry (A := A) (hp i)
    ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1⟩
  have hpOrd : StrictMono p := fun _ _ hi ↦ lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right (Q.p_order hi) N.scale_pos)
  have hpu := hpOrd (by decide : (0 : Fin 3) < 1)
  have hpv := hpOrd (by decide : (1 : Fin 3) < 2)
  have hp₀ (i : Fin 3) : 0 < p i := hh.trans (hG i).1
  have hq₀ : 0 < q := lastWordCayleyCoordinate_pos _ _
  have hUq : p 0 < q := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right Q.p_first N.scale_pos)
  have hqV : q < p 1 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right ((Q.x_order (by decide : (0 : Fin 7) < 1)).trans Q.first_p) N.scale_pos)
  obtain ⟨hδ₁, hq₁, _⟩ := D.root_bounds
  have h₁ := (lastWordCayley_conjugate_root_product N.amp_pos
    (directResidual_factor_constant D.factor)).2
  have hroot : r * D.δ * (p 0 * p 1 * p 2) < 1 := by nlinarith only [h₁]
  have hM : 0 < M := by
    unfold M
    exact mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one N.amp_pos))
      (hp₀ 0)) (hp₀ 1)) (hp₀ 2)) hr
  obtain ⟨hW₂, hW₁⟩ := directResidual_ordinary_readouts hM D.width N.width_quadratic (N.width_nonneg 1)
  obtain ⟨hh₃, hAl, hAu, hR, hFee⟩ := directLast_high_origin_bounds hh hh₁ hh₂ N.center_pos hAh
    hr D.δ_pos (hG 0).1 hpu hpv hP hroot N.cayley_late_fee
  have hRead : lastWordCayleyFrequency A q = Q.x 0 / N.scale := lastWordCayleyFrequency_coordinate _ _
  have hS : q - q⁻¹ = Q.x 0 / N.scale - A := by
    unfold lastWordCayleyFrequency at hRead
    linarith only [hRead]
  have hS₀ : 0 < q - q⁻¹ := sub_pos.mpr (((inv_lt_one₀ hq₀).mpr hq₁).trans hq₁)
  have hF := N.flat_first_height
  change lastWordFlatFrequency A (Q.x 0 / N.scale) < directLastFirstHeight (u 0) (u 1) (u 2) at hF
  rw [directLast_flat_relative (div_pos (Q.x_pos 0) N.scale_pos),
    ← hS, (hG 0).2.2.2, (hG 1).2.2.2] at hF
  obtain ⟨hUpper, hTight⟩ := directLast_high_origin_frequency_cap hh hh₁ hh₂ hA hAl hAu (hG 0).1
    (D.first_pole_lt_one hP).le hpu (hG 2).2.1 (hG 2).2.2.1.le hP.le hS₀ hF
  have hZero : (lastWordCayleyFrequency A q - Q.x 0 / N.scale) *
      (lastWordCayleyFrequency A q - Q.x 1 / N.scale) *
      (lastWordCayleyFrequency A q - Q.x 6 / N.scale) = 0 := by
    rw [hRead, sub_self, zero_mul, zero_mul]
  have hE := directResidual_factor_ratio N.amp_pos hq₀
    (hp₀ 0) (hp₀ 1) (hp₀ 2) hr D.δ_pos D.discriminant D.factor true
    (by simpa only [if_true] using hZero)
  apply directLast_high_origin_contact_impossible hh hh₂ hh₃ N.center_pos hAh hr hrh
    (hrh.trans hh₁) D.δ_pos hδ₁ D.discriminant (hG 0).1 hUq hqV hpv hq₁ hP hR hFee
    hUpper hTight hW₂ hW₁
  simpa only [if_true, neg_mul_neg] using hE

end SPR.N7
