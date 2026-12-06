import SPR.N7.LastWordNormalizedHeadPrices
import SPR.N7.DirectLastPoleRatio
import SPR.N7.LastWordDefiniteNormalization

/-!
# Normalized lower spectrum on the true direct ordinary width face

A single positive change of squared frequency sends the imaginary
radius of the same residual to two. It preserves the zero coefficient
of the ordinary even width and the strict late price of the actual source.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Data of the direct chart after the common positive frequency scaling. -/
structure DirectLastNormalizedChart {K : Box 7} {b : ℝ[X]} (Q : DirectLastSpectra K b) where
  scale : ℝ
  scale_pos : 0 < scale
  center : ℝ
  center_pos : 0 < center
  amp : ℝ
  amp_pos : 0 < amp
  width : ℝ[X]
  width_degree : width.natDegree ≤ 3
  width_nonneg : ∀ i, 0 ≤ width.coeff i
  width_constant : 0 < width.coeff 0
  width_quadratic : width.coeff 2 = 0
  amp_eq : amp ^ 2 = 1 + width.coeff 3
  spectrum : ∀ t : ℝ,
    ((t - Q.x 0 / scale) * (t - Q.x 1 / scale) * (t - Q.x 6 / scale)) ^ 2 -
      ((t - Q.x 4 / scale) * (t - Q.x 5 / scale)) ^ 2 *
        (amp ^ 2 * ((t - center) ^ 2 + 4)) =
      (Q.p 0 / scale - t) * (Q.p 1 / scale - t) * (Q.p 2 / scale - t) * width.eval t
  head_prices :
    let U (t : ℝ) := √((t - center) ^ 2 + 4) / t
    0 < lastWordDD (Q.p 0 / scale) (Q.p 1 / scale) (Q.p 2 / scale)
      (fun t ↦ (t - Q.x 0 / scale) * U t) ∧
    0 < lastWordDD (Q.p 0 / scale) (Q.p 1 / scale) (Q.p 2 / scale)
      (fun t ↦ (Q.x 6 / scale - t) * U t)
  late_price :
    (((Q.p 1 / scale - center) ^ 2 + 4) / (Q.p 1 / scale) ^ 2) <
      (((Q.p 2 / scale - center) ^ 2 + 4) / (Q.p 2 / scale) ^ 2)

/-- Normalize the same physical lower spectrum and the same late source
price, allowing the ordinary cubic coefficient to vanish. -/
theorem DirectLastSourceRoots.normalized_chart {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (R : DirectLastSourceRoots Q) (hb : b.natDegree ≤ 7)
    (hW₀ : 0 < (evenWidth K).coeff 0) (hW₂ : (evenWidth K).coeff 2 = 0)
    (hWpos : ∀ t > 0, 0 < (evenWidth K).eval t)
    (hWn : ∀ i, 0 ≤ (evenWidth K).coeff i) : Nonempty (DirectLastNormalizedChart Q) := by
  have htop := Q.residual_top hb
  have hH₂ : 0 < Q.H.coeff 2 := by
    rw [htop]
    exact add_pos_of_pos_of_nonneg Q.gain_pos (hWn 3)
  obtain ⟨hH₁, hdisc⟩ := R.definite_residual hb hWpos hWn (Or.inr hW₂)
  obtain ⟨A, hA, B, hB, he⟩ := lastWord_definite_residual_form Q.residual_degree hH₂ hH₁ hdisc
  let l := B / 2
  have hl : 0 < l := div_pos hB (by norm_num)
  let d := Q.gain * l ^ 3
  have hd : 0 < d := mul_pos Q.gain_pos (pow_pos hl _)
  let W := C (1 / d) * (evenWidth K).comp (C l * X)
  let k := Real.sqrt (Q.H.coeff 2 / Q.gain)
  have hA' : 0 < A / l := div_pos hA hl
  have hk₂ : k ^ 2 = Q.H.coeff 2 / Q.gain :=
    Real.sq_sqrt (div_nonneg hH₂.le Q.gain_pos.le)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hH₂ Q.gain_pos)
  have hWread (i : ℕ) : W.coeff i = (1 / d * l ^ i) * (evenWidth K).coeff i :=
    lastWord_width_scale_coeff (evenWidth K) hl (one_div_pos.mpr hd) i
  have hcoeffpos (i : ℕ) : 0 < 1 / d * l ^ i :=
    mul_pos (one_div_pos.mpr hd) (pow_pos hl _)
  have hWd : W.natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hWread, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hi), mul_zero]
    unfold evenWidth
    compute_degree
  have hWtop : W.coeff 3 = (evenWidth K).coeff 3 / Q.gain := by
    rw [hWread]
    unfold d
    field_simp [Q.gain_pos.ne', hl.ne']
  have hK : k ^ 2 = 1 + W.coeff 3 := by
    rw [hk₂, hWtop, htop, add_div, div_self Q.gain_pos.ne']
  have hq := Q.square_difference hb
  have hraw := lastWord_definite_residual_scale Q.gain_pos hB he
    (σ := 1) (by simpa only [C_1, one_mul, DirectLastSpectra.upperCubic,
      DirectLastSpectra.lowerPair] using hq)
  have hhead := R.strict_divided_differences hb
  have hp₀₁ := Q.p_order (by decide : (0 : Fin 3) < 1)
  have hp₁₂ := Q.p_order (by decide : (1 : Fin 3) < 2)
  have hhead' :=
    lastWord_normalized_head_prices Q.gain_pos hB hH₂ he Q.p_pos hp₀₁ hp₁₂ hhead.1 hhead.2
  refine ⟨⟨l, hl, A / l, hA', k, hk, W, hWd, ?_, ?_, ?_, hK, ?_, hhead', ?_⟩⟩
  · intro i
    rw [hWread]
    exact mul_nonneg (hcoeffpos i).le (hWn i)
  · rw [hWread]
    exact mul_pos (hcoeffpos 0) hW₀
  · rw [hWread, hW₂, mul_zero]
  · intro t
    rw [hk₂]
    exact hraw t
  · have hlate := R.late_residual_ratio hb
    have hnorm (t : ℝ) (ht : 0 < t) :
        ((t / l - A / l) ^ 2 + 4) / (t / l) ^ 2 =
          Q.H.eval t / (Q.H.coeff 2 * t ^ 2) := by
      rw [he]
      unfold l
      field_simp [ht.ne', hB.ne', hH₂.ne']
      ring
    have h₁ := Q.p_pos.trans (Q.p_order (by decide : (0 : Fin 3) < 1))
    have h₂ := h₁.trans (Q.p_order (by decide : (1 : Fin 3) < 2))
    rw [hnorm _ h₁, hnorm _ h₂]
    have e (t : ℝ) : Q.H.eval t / (Q.H.coeff 2 * t ^ 2) =
        Q.H.eval t / t ^ 2 / Q.H.coeff 2 := by rw [div_div, mul_comm (t ^ 2)]
    rw [e, e]
    exact div_lt_div_of_pos_right hlate hH₂

end SPR.N7
