import SPR.N7.EndpointAssembly
import SPR.N7.DirectLastLargeProductExclusion
import SPR.N7.DirectLastAffineHead

/-!
# Reduction of the positive-constant last word to small pole product

Both affine and cubic positive-constant sources lie after the
residual center at their first lower contact. The large-product
exclusion uses this same normalized source and the same witness.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The small-product remainder on the original minimal stable
failing box, with the actual normalized lower spectrum. -/
def DirectLastSmallProductExclusion : Prop :=
  ∀ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)), K.Stable → ¬ K.HasSPR →
    (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) →
    physicalPhaseWordKind (numeratorPoly D.weak) = .infinity →
    T.phaseWord B = [1, 1, 2, 3, 4, 4, 5] →
    width K 3 = 0 → 0 < width K 0 → width K 4 = 0 →
    ∀ (Q : DirectLastSpectra K B.core) (R : DirectLastSourceRoots Q)
      (N : DirectLastNormalizedChart Q),
      Q.x = (fun i ↦ (T.frequency (directLastRow i)) ^ 2) →
      R.u < Q.x 2 → Q.x 2 < Q.p 1 → Q.p 1 < Q.x 3 → Q.x 3 < R.v →
      lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
        lastWordCayleyCoordinate N.center (Q.p 1 / N.scale) < 13 / 2 → False

/-- The true positive-constant source has its first lower contact
strictly beyond the residual center for every ordinary width. -/
theorem DirectLastNormalizedChart.first_after_center {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) :
    N.scale * N.center < Q.x 0 := by
  rcases (N.width_nonneg 3).eq_or_lt with hz | hpos
  · exact N.affine_first_after_center hz.symm
  obtain ⟨D⟩ := N.cayley_data hpos
  let q := lastWordCayleyCoordinate N.center (Q.x 0 / N.scale)
  have hq : 1 < q := D.root_bounds.2.1
  have hRel : 0 < q - q⁻¹ := sub_pos.mpr (((inv_lt_one₀ (zero_lt_one.trans hq)).mpr hq).trans hq)
  have hRead : N.center + q - q⁻¹ = Q.x 0 / N.scale := lastWordCayleyFrequency_coordinate _ _
  have hB : N.center < Q.x 0 / N.scale := by linarith only [hRead, hRel]
  exact mul_comm N.center N.scale ▸ (lt_div_iff₀ N.scale_pos).mp hB

/-- Large products of the first two real poles have already been
excluded on the original positive-constant face. -/
theorem directLastPositiveConstantExclusion_of_small_product
    (hsmall : DirectLastSmallProductExclusion) : DirectLastPositiveConstantExclusion := by
  intro K D T B hs hf hmin hk hw hw₃ hwidth hw₄
  obtain ⟨_, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 7 := hd.trans_le (by decide)
  obtain ⟨Q, R, hx, _, hub, hby, hyc, hcv⟩ := T.direct_last_source_positions hs hf D B hk hw
  have hW₀ : 0 < (evenWidth K).coeff 0 := by
    simpa only [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff,
      if_true, if_false, add_zero, zero_add] using hwidth
  have hW₂ : (evenWidth K).coeff 2 = 0 := by
    norm_num [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, hw₄]
  have hW (i : ℕ) : 0 ≤ (evenWidth K).coeff i := by
    simp only [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    have h₀ := width_nonneg K 0
    have h₂ := width_nonneg K 2
    have h₄ := width_nonneg K 4
    have h₆ := width_nonneg K 6
    split_ifs <;> positivity
  obtain ⟨N⟩ := R.normalized_chart hb hW₀ hW₂ (fun _ ht ↦ (parity_widths_pos hs hf ht).1) hW
  by_cases hP : 13 / 2 ≤ lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
    lastWordCayleyCoordinate N.center (Q.p 1 / N.scale)
  · exact T.direct_last_large_product_impossible hs hf D B hk hw R hx hub hby hyc hcv N
      N.first_after_center hP
  · exact hsmall K D T B hs hf hmin hk hw hw₃ hwidth hw₄ Q R N hx hub hby hyc hcv (lt_of_not_ge hP)

end SPR.N7
