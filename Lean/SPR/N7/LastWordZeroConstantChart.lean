import SPR.N7.LastWordNormalizedHeadPrices
import SPR.N7.LastWordDefiniteNormalization
import SPR.N7.OriginLastPoleRatio
import SPR.N7.DirectLastPoleRatio

/-!
# The common normalized chart of both zero-constant lower widths

The physical contact positions use one positive change of units.
The same width is scaled coefficientwise and still vanishes at the
physical origin. This chart applies to the direct and reflected word.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The zero-constant chart retains the ordinary width and the same five lower rows. -/
structure LastWordZeroConstantChart (p : Fin 3 → ℝ) (x : Fin 7 → ℝ) where
  scale : ℝ
  scale_pos : 0 < scale
  center : ℝ
  center_pos : 0 < center
  amp : ℝ
  amp_pos : 0 < amp
  width : ℝ[X]
  width_degree : width.natDegree ≤ 3
  width_nonneg : ∀ i, 0 ≤ width.coeff i
  width_constant : width.coeff 0 = 0
  width_pos : ∀ t > 0, 0 < width.eval t
  amp_eq : amp ^ 2 = 1 + width.coeff 3
  spectrum : ∀ t : ℝ,
    ((t - x 0 / scale) * (t - x 1 / scale) * (t - x 6 / scale)) ^ 2 -
      ((t - x 4 / scale) * (t - x 5 / scale)) ^ 2 *
        (amp ^ 2 * ((t - center) ^ 2 + 4)) =
      (p 0 / scale - t) * (p 1 / scale - t) * (p 2 / scale - t) * width.eval t
  head_prices :
    let U (t : ℝ) := √((t - center) ^ 2 + 4) / t
    0 < lastWordDD (p 0 / scale) (p 1 / scale) (p 2 / scale)
      (fun t ↦ (t - x 0 / scale) * U t) ∧
    0 < lastWordDD (p 0 / scale) (p 1 / scale) (p 2 / scale)
      (fun t ↦ (x 6 / scale - t) * U t)
  late_price :
    (((p 1 / scale - center) ^ 2 + 4) / (p 1 / scale) ^ 2) <
      (((p 2 / scale - center) ^ 2 + 4) / (p 2 / scale) ^ 2)

/-- Normalize the genuine zero-constant spectrum and keep the strict
height ratio at the same two physical poles. -/
theorem lastWord_zeroConstant_chart {p : Fin 3 → ℝ} {x : Fin 7 → ℝ} {W H : ℝ[X]}
    {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hWdeg : W.natDegree ≤ 3)
    (hWn : ∀ i, 0 ≤ W.coeff i) (hW₀ : W.coeff 0 = 0)
    (hWpos : ∀ t > 0, 0 < W.eval t)
    (hHd : H.natDegree ≤ 2) (hH₁ : H.coeff 1 < 0)
    (hdisc : H.coeff 1 ^ 2 < 4 * H.coeff 0 * H.coeff 2)
    (htop : H.coeff 2 = γ + σ * W.coeff 3)
    (hp₀ : 0 < p 0) (hp₀₁ : p 0 < p 1) (hp₁₂ : p 1 < p 2)
    (head : 0 < lastWordDD (p 0) (p 1) (p 2)
        (fun t ↦ (t - x 0) * √(H.eval t / γ) / t) ∧
      0 < lastWordDD (p 0) (p 1) (p 2)
        (fun t ↦ (x 6 - t) * √(H.eval t / γ) / t))
    (hlate : H.eval (p 1) / (p 1) ^ 2 < H.eval (p 2) / (p 2) ^ 2)
    (hS : C γ * ((X - C (x 0)) * (X - C (x 1)) * (X - C (x 6))) ^ 2 -
      ((X - C (x 4)) * (X - C (x 5))) ^ 2 * H =
        C σ * sourceTriple (p 0) (p 1) (p 2) * W) :
    Nonempty (LastWordZeroConstantChart p x) := by
  have hH₂ : 0 < H.coeff 2 := by
    rw [htop]
    exact add_pos_of_pos_of_nonneg hγ (mul_nonneg hσ.le (hWn 3))
  obtain ⟨A, hA, B, hB, he⟩ := lastWord_definite_residual_form hHd hH₂ hH₁ hdisc
  let l := B / 2
  have hl : 0 < l := div_pos hB (by norm_num)
  let d := γ * l ^ 3
  have hd : 0 < d := mul_pos hγ (pow_pos hl _)
  let W' := C (σ / d) * W.comp (C l * X)
  let k := Real.sqrt (H.coeff 2 / γ)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hH₂ hγ)
  have hk₂ : k ^ 2 = H.coeff 2 / γ := Real.sq_sqrt (div_nonneg hH₂.le hγ.le)
  have hread (i : ℕ) : W'.coeff i = (σ / d * l ^ i) * W.coeff i :=
    lastWord_width_scale_coeff W hl (div_pos hσ hd) i
  have hW'd : W'.natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hread, coeff_eq_zero_of_natDegree_lt (hWdeg.trans_lt hi), mul_zero]
  have hW't : W'.coeff 3 = σ * W.coeff 3 / γ := by
    rw [hread]
    unfold d
    field_simp [hγ.ne', hl.ne']
  have hK : k ^ 2 = 1 + W'.coeff 3 := by
    rw [hk₂, hW't, htop, add_div, div_self hγ.ne']
  have hp₁ := hp₀.trans hp₀₁
  have hp₂ := hp₁.trans hp₁₂
  have hhead := lastWord_normalized_head_prices hγ hB hH₂ he hp₀ hp₀₁ hp₁₂ head.1 head.2
  refine ⟨⟨l, hl, A / l, div_pos hA hl, k, hk, W', hW'd, ?_, ?_, ?_, hK, ?_, hhead, ?_⟩⟩
  · intro i
    rw [hread]
    exact mul_nonneg (mul_pos (div_pos hσ hd) (pow_pos hl i)).le (hWn i)
  · rw [hread, hW₀, mul_zero]
  · intro t ht
    simp only [W', eval_mul, eval_C, eval_comp, eval_X]
    exact mul_pos (div_pos hσ hd) (hWpos _ (mul_pos hl ht))
  · intro t
    rw [hk₂]
    exact lastWord_definite_residual_scale hγ hB he hS t
  · have hnorm (t : ℝ) (ht : 0 < t) :
        ((t / l - A / l) ^ 2 + 4) / (t / l) ^ 2 =
          H.eval t / (H.coeff 2 * t ^ 2) := by
      rw [he]
      unfold l
      field_simp [ht.ne', hB.ne', hH₂.ne']
      ring
    rw [hnorm _ hp₁, hnorm _ hp₂]
    have e (t : ℝ) : H.eval t / (H.coeff 2 * t ^ 2) =
        H.eval t / t ^ 2 / H.coeff 2 := by rw [div_div, mul_comm (t ^ 2)]
    rw [e, e]
    exact div_lt_div_of_pos_right hlate hH₂

/-- The real origin word produces the common chart on its own reciprocal frequency axis. -/
theorem OriginLastSourceRoots.zeroConstant_chart {K : Box 7} {b : ℝ[X]}
    {Q : OriginLastSpectra K b} (R : OriginLastSourceRoots Q)
    (hs : K.Stable) (hf : ¬ K.HasSPR) (hb : b.natDegree ≤ 6) :
    Nonempty (LastWordZeroConstantChart Q.p Q.x) := by
  obtain ⟨h₁, hdisc⟩ := R.definite_residual hs hf hb
  obtain ⟨hWdeg, hWn, hW₀⟩ := reciprocalEvenWidth_readout K
  have hp₀₁ := Q.p_order (by decide : (0 : Fin 3) < 1)
  have hp₁₂ := Q.p_order (by decide : (1 : Fin 3) < 2)
  have hhead := R.strict_divided_differences hb
  exact lastWord_zeroConstant_chart Q.gain_pos Q.scale_pos hWdeg hWn hW₀ (fun _ ht ↦ reciprocalEvenWidth_pos hs hf ht)
    Q.residual_degree
    h₁ hdisc (Q.residual_top hb) Q.p_pos hp₀₁ hp₁₂ hhead (R.late_residual_ratio hb) (Q.square_difference hb)

/-- On the selected direct zero-constant face, retain the very same
actual lower rows and ordinary width. -/
theorem DirectLastSourceRoots.zeroConstant_chart {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (R : DirectLastSourceRoots Q) (hb : b.natDegree ≤ 7)
    (hW₀ : (evenWidth K).coeff 0 = 0) (hWpos : ∀ t > 0, 0 < (evenWidth K).eval t)
    (hWn : ∀ i, 0 ≤ (evenWidth K).coeff i) :
    Nonempty (LastWordZeroConstantChart Q.p Q.x) := by
  obtain ⟨h₁, hdisc⟩ := R.definite_residual hb hWpos hWn (Or.inl hW₀)
  have hWdeg : (evenWidth K).natDegree ≤ 3 := by unfold evenWidth; compute_degree
  have hp₀₁ := Q.p_order (by decide : (0 : Fin 3) < 1)
  have hp₁₂ := Q.p_order (by decide : (1 : Fin 3) < 2)
  have hhead := R.strict_divided_differences hb
  refine lastWord_zeroConstant_chart Q.gain_pos zero_lt_one hWdeg hWn hW₀ hWpos Q.residual_degree
    h₁ hdisc (by simpa only [one_mul] using Q.residual_top hb) Q.p_pos hp₀₁ hp₁₂ hhead (R.late_residual_ratio hb) ?_
  simpa only [C_1, one_mul, DirectLastSpectra.upperCubic, DirectLastSpectra.lowerPair] using
    Q.square_difference hb

end SPR.N7
