import SPR.N7.DirectLastCayleyData
import SPR.N7.DirectResidualRootBranch
import SPR.N7.DirectResidualFirstContact

/-!
# Actual early and late screens for the three residual roots

The ordinary first two width coefficients and the two true contact
ratios are read in the same Cayley coordinates. The late source
fee excludes the large conjugate branch. The early contact then
bounds the common product of all three residual factors.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The normalized squared radius reads the same positive-sheet amplitude. -/
theorem lastWordCayleyAmplitude_sq (A : ℝ) {q : ℝ} (hq : q ≠ 0) :
    (q + q⁻¹) ^ 2 = (lastWordCayleyFrequency A q - A) ^ 2 + 4 := by
  unfold lastWordCayleyFrequency
  field_simp [hq]
  ring

/-- The constant coefficient of the factored lift gives the common product. -/
theorem directResidual_factor_constant {A s a d e f k u v w r σ δ : ℝ}
    (h : lastWordCayleySextic A s a d e f k =
      C (-(1 + k)) * ((X - C u) * (X - C v) * (X - C w)) *
        ((X - C r) * lastWordCayleyQuadratic σ δ)) :
    1 - k = -(1 + k) * (u * v * w) * (r * δ) := by
  have he := congrArg (eval 0) h
  simp only [lastWordCayleySextic, lastWordCayleyFactor, lastWordCayleyQuadratic, eval_sub, eval_neg,
    eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one] at he
  linear_combination he

/-- The normalized true late source fee has the exact sign on the
corresponding two positive sheet parameters. -/
theorem DirectLastNormalizedChart.cayley_late_fee {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) :
    let v := lastWordCayleyCoordinate N.center (Q.p 1 / N.scale)
    let w := lastWordCayleyCoordinate N.center (Q.p 2 / N.scale)
    2 * (v + w) < N.center * (v * w - 1) := by
  let p := fun i ↦ Q.p i / N.scale
  let v := lastWordCayleyCoordinate N.center (p 1)
  let w := lastWordCayleyCoordinate N.center (p 2)
  let A := N.center
  have hpv := div_pos (Q.p_pos.trans (Q.p_order (by decide : (0 : Fin 3) < 1))) N.scale_pos
  have hpw := div_pos (Q.p_pos.trans (Q.p_order (by decide : (0 : Fin 3) < 2))) N.scale_pos
  have hv := lastWordCayleyCoordinate_pos A (p 1)
  have hw := lastWordCayleyCoordinate_pos A (p 2)
  have hVo : lastWordCayleyFrequency A v = p 1 := lastWordCayleyFrequency_coordinate _ _
  have hWo : lastWordCayleyFrequency A w = p 2 := lastWordCayleyFrequency_coordinate _ _
  have hvw : v < w := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right (Q.p_order (by decide : (1 : Fin 3) < 2)) N.scale_pos)
  apply directResidual_late_pole_fee hv hvw (hVo.symm ▸ hpv) (hWo.symm ▸ hpw)
  rw [hVo, hWo]
  apply (sq_lt_sq₀ (div_pos (add_pos hv (inv_pos.mpr hv)) hpv).le
    (div_pos (add_pos hw (inv_pos.mpr hw)) hpw).le).mp
  simp only [div_pow]
  rw [lastWordCayleyAmplitude_sq A hv.ne', lastWordCayleyAmplitude_sq A hw.ne',
    hVo, hWo]
  simpa only [div_pow] using N.late_price

/-- The residual constant, first contact and residual product are all
read after the same original frequency normalization. -/
theorem DirectLastCayleyData.root_bounds {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q} (S : DirectLastCayleyData N) :
    let h := lastWordCayleyCoordinate N.center 0
    let r := lastWordCayleyCoordinate N.center (-S.T)
    let q := lastWordCayleyCoordinate N.center (Q.x 0 / N.scale)
    S.δ < 1 ∧ 1 < q ∧ r * S.δ < h ^ 3 := by
  let A := N.center
  let k := N.amp
  let x := fun i ↦ Q.x i / N.scale
  let p := fun i ↦ Q.p i / N.scale
  let h := lastWordCayleyCoordinate A 0
  let r := lastWordCayleyCoordinate A (-S.T)
  let u := lastWordCayleyCoordinate A (p 0)
  let v := lastWordCayleyCoordinate A (p 1)
  let w := lastWordCayleyCoordinate A (p 2)
  let q := lastWordCayleyCoordinate A (x 0)
  let z := lastWordCayleyCoordinate A (x 4)
  let d := S.δ
  let s := S.σ
  have hx : StrictMono x := fun _ _ hij ↦ div_lt_div_of_pos_right (Q.x_order hij) N.scale_pos
  have hp : StrictMono p := fun _ _ hij ↦ div_lt_div_of_pos_right (Q.p_order hij) N.scale_pos
  have hh := lastWordCayleyCoordinate_pos A 0
  have hr := lastWordCayleyCoordinate_pos A (-S.T)
  have hu := lastWordCayleyCoordinate_pos A (p 0)
  have hv := lastWordCayleyCoordinate_pos A (p 1)
  have hw := lastWordCayleyCoordinate_pos A (p 2)
  have hz := lastWordCayleyCoordinate_pos A (x 4)
  have hfreq_h : lastWordCayleyFrequency A h = 0 := lastWordCayleyFrequency_coordinate _ _
  have hfreq_q : lastWordCayleyFrequency A q = x 0 := lastWordCayleyFrequency_coordinate _ _
  have hfreq_z : lastWordCayleyFrequency A z = x 4 := lastWordCayleyFrequency_coordinate _ _
  have hcenter : A = h⁻¹ - h := by unfold lastWordCayleyFrequency at hfreq_h; linarith only [hfreq_h]
  have hh₁ : h < 1 := by
    have hOne : (1 : ℝ) ∈ Set.Ioi 0 := by norm_num [Set.mem_Ioi]
    have ht : lastWordCayleyFrequency A 1 = A := by simp [lastWordCayleyFrequency]
    apply ((lastWordCayleyFrequency_strictMono A).lt_iff_lt
      (show h ∈ Set.Ioi (0 : ℝ) from hh) hOne).mp
    rw [hfreq_h, ht]
    exact N.center_pos
  have hrh : r < h := lastWordCayleyCoordinate_strictMono A (neg_lt_zero.mpr S.T_pos)
  have hhu : h < u := lastWordCayleyCoordinate_strictMono A (div_pos Q.p_pos N.scale_pos)
  have huv : u < v := lastWordCayleyCoordinate_strictMono A (hp (by decide : (0 : Fin 3) < 1))
  have hvw : v < w := lastWordCayleyCoordinate_strictMono A (hp (by decide : (1 : Fin 3) < 2))
  have hlate₁ : v < z := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right Q.p_second N.scale_pos)
  have hlate₂ : z < w := lastWordCayleyCoordinate_strictMono A
    ((hx (by decide : (4 : Fin 7) < 5)).trans (div_lt_div_of_pos_right Q.second_p N.scale_pos))
  have huq : u < q := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right Q.p_first N.scale_pos)
  have hqv : q < v := lastWordCayleyCoordinate_strictMono A
    ((hx (by decide : (0 : Fin 7) < 1)).trans (div_lt_div_of_pos_right Q.first_p N.scale_pos))
  have hμ : 0 < (1 + k) ^ 2 * u * v * w * r := by
    have hk := N.amp_pos
    positivity
  have hk := N.amp_pos
  have hθ := (lastWordCayley_conjugate_root_product hk (directResidual_factor_constant S.factor)).2
  have ⟨hs, hW⟩ := directResidual_ordinary_readouts hμ S.width N.width_quadratic (N.width_nonneg 1)
  change (1 - d) * s = d * ((r⁻¹ - r) - 3 * A) at hs
  change 0 ≤ (1 + d) ^ 2 - s ^ 2 - d * ((r⁻¹ - r) ^ 2 - 3 * A * (r⁻¹ - r) + 3 * A ^ 2) at hW
  rw [hcenter] at hs hW
  have hθfee := N.cayley_late_fee
  change 2 * (v + w) < A * (v * w - 1) at hθfee
  rw [hcenter] at hθfee
  have hlate := directResidual_factor_ratio hk hz hu hv hw hr S.δ_pos S.discriminant S.factor false
    (by
      simp only [Bool.false_eq_true, if_false]
      change (lastWordCayleyFrequency A z - x 4) * (lastWordCayleyFrequency A z - x 5) = 0
      rw [hfreq_z, sub_self, zero_mul])
  change directCayley r z * directCayley u z *
    ((z ^ 2 + s * z + d) / (1 - s * z + d * z ^ 2)) *
      (directCayley v z * directCayley w z) = -1 at hlate
  have hlate' :
      directCayley r z * directCayley u z * ((z ^ 2 + s * z + d) / (1 - s * z + d * z ^ 2)) *
        (directCayley v z * (-directCayley w z)) = 1 := by
    rw [mul_neg, mul_neg, hlate, neg_neg]
  have hd₁ := directResidual_conjugate_constant_lt_one hr hrh hh₁ hhu huv hlate₁ hlate₂
    S.δ_pos S.discriminant hθ hθfee hs hW hlate'
  have hearly := directResidual_factor_ratio hk (lastWordCayleyCoordinate_pos A (x 0)) hu hv hw hr
    S.δ_pos S.discriminant S.factor true
    (by
      simp only [if_true]
      change (lastWordCayleyFrequency A q - x 0) * (lastWordCayleyFrequency A q - x 1) *
        (lastWordCayleyFrequency A q - x 6) = 0
      rw [hfreq_q, sub_self, zero_mul, zero_mul])
  change directCayley r q * directCayley u q *
    ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
      (directCayley v q * directCayley w q) = 1 at hearly
  have hearly' :
      directCayley r q * directCayley u q * ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
        ((-directCayley v q) * (-directCayley w q)) = 1 := by simpa only [neg_mul_neg] using hearly
  have hq₁ := directResidual_first_contact_gt_one hr hrh hhu huq hqv hvw
    S.δ_pos hd₁ S.discriminant hs hW hearly'
  have hN : 0 < q ^ 2 + s * q + d := by nlinarith only [S.discriminant, sq_nonneg (2 * q + s)]
  refine ⟨hd₁, hq₁, directResidual_product hh hh₁ hr hrh S.δ_pos hd₁ hhu huq hq₁ hqv hvw
    ?_ ?_ hθ ?_ hN ?_⟩
  · simpa only [one_div] using hs
  · simpa only [one_div] using hW
  · simpa only [one_div] using hθfee
  · linear_combination hearly'

end SPR.N7
