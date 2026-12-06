import SPR.N7.LastWordZeroConstantChart
import SPR.N7.DirectResidualRealFactor
import SPR.N7.DirectLastCayleyReadouts

/-!
# The physical zero reading of a genuine common-constant spectrum

The ordinary zero width chooses the actual positive Cayley sheet.
Factoring the zero-frequency root retains both residual coefficients
and the same true squared spectrum.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Two residual factors remain after the physical-origin root is removed. -/
structure LastWordZeroConstantFactor {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (N : LastWordZeroConstantChart p x) where
  σ : ℝ
  δ : ℝ
  factor :
    let h := lastWordCayleyCoordinate N.center 0
    let u := fun i ↦ lastWordCayleyCoordinate N.center (p i / N.scale)
    lastWordCayleySextic N.center (x 0 / N.scale) (x 1 / N.scale) (x 4 / N.scale)
      (x 5 / N.scale) (x 6 / N.scale) N.amp =
        C (-(1 + N.amp)) * ((X - C (u 0)) * (X - C (u 1)) * (X - C (u 2))) *
          ((X - C h) * lastWordCayleyQuadratic σ δ)
  width :
    let h := lastWordCayleyCoordinate N.center 0
    let u := fun i ↦ lastWordCayleyCoordinate N.center (p i / N.scale)
    N.width = C ((1 + N.amp) ^ 2 * u 0 * u 1 * u 2 * h) *
      directResidualWidthShape N.center N.center δ σ

/-- The same strictly ordered actual contacts identify all four roots
and the exact ordinary width on the physical zero-constant face. -/
theorem LastWordZeroConstantChart.residual_factor {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (N : LastWordZeroConstantChart p x) (hx : StrictMono x) (hp : StrictMono p)
    (hp₀ : 0 < p 0) (hps : p 0 < x 0) (hap : x 1 < p 1)
    (hpd : p 1 < x 4) (hep : x 5 < p 2) (hpf : p 2 < x 6) :
    Nonempty (LastWordZeroConstantFactor N) := by
  let A := N.center
  let k := N.amp
  let l := N.scale
  let P := fun i ↦ p i / l
  let Y := fun i ↦ x i / l
  let h := lastWordCayleyCoordinate A 0
  let u := fun i ↦ lastWordCayleyCoordinate A (P i)
  let F := lastWordCayleySextic A (Y 0) (Y 1) (Y 4) (Y 5) (Y 6) k
  have hp' : StrictMono P := fun _ _ hi ↦ div_lt_div_of_pos_right (hp hi) N.scale_pos
  have hx' : StrictMono Y := fun _ _ hi ↦ div_lt_div_of_pos_right (hx hi) N.scale_pos
  have hP₀ : 0 < P 0 := div_pos hp₀ N.scale_pos
  have hs₀ : P 0 < Y 0 := div_lt_div_of_pos_right hps N.scale_pos
  have hs₁ : Y 1 < P 1 := div_lt_div_of_pos_right hap N.scale_pos
  have hD₁ : P 1 < Y 4 := div_lt_div_of_pos_right hpd N.scale_pos
  have hD₂ : Y 5 < P 2 := div_lt_div_of_pos_right hep N.scale_pos
  have hL : P 2 < Y 6 := div_lt_div_of_pos_right hpf N.scale_pos
  have hs : Y 0 < Y 1 := hx' (by decide)
  have hD : Y 4 < Y 5 := hx' (by decide)
  have hzero (t : ℝ)
      (hP : 0 < -(t - Y 0) * (t - Y 1) * (t - Y 6))
      (hD : 0 < (t - Y 4) * (t - Y 5))
      (hW : (P 0 - t) * (P 1 - t) * (P 2 - t) * N.width.eval t = 0) :
      F.eval (lastWordCayleyCoordinate A t) = 0 := by
    have he := N.spectrum t
    change ((t - Y 0) * (t - Y 1) * (t - Y 6)) ^ 2 -
      ((t - Y 4) * (t - Y 5)) ^ 2 * (k ^ 2 * ((t - A) ^ 2 + 4)) = _ at he
    rw [hW] at he
    exact (lastWordCayleySextic_contact N.amp_pos hP hD (sub_eq_zero.mp he)).1
  have hleft {t : ℝ} (ht : t < Y 0)
      (hW : (P 0 - t) * (P 1 - t) * (P 2 - t) * N.width.eval t = 0) :
      F.eval (lastWordCayleyCoordinate A t) = 0 := by
    apply hzero t _ _ hW
    · exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (neg_pos.mpr (sub_neg.mpr ht)) (sub_neg.mpr (ht.trans hs)))
        (sub_neg.mpr (ht.trans (hx' (by decide : (0 : Fin 7) < 6))))
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (ht.trans (hx' (by decide : (0 : Fin 7) < 4))))
        (sub_neg.mpr (ht.trans (hx' (by decide : (0 : Fin 7) < 5))))
  have hw₀ : N.width.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, N.width_constant]
  have hhF : F.eval h = 0 := hleft (hP₀.trans hs₀) (by rw [hw₀, mul_zero])
  have hroot (i : Fin 3) : F.eval (u i) = 0 := by
    fin_cases i
    · change F.eval (u 0) = 0
      exact hleft (t := P 0) hs₀ (by rw [sub_self, zero_mul, zero_mul, zero_mul])
    · change F.eval (u 1) = 0
      apply hzero (P 1)
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (hs.trans hs₁))) (sub_pos.mpr hs₁))
          (sub_neg.mpr (hD₁.trans (hx' (by decide : (4 : Fin 7) < 6))))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hD₁) (sub_neg.mpr (hD₁.trans hD))
      · rw [sub_self, mul_zero, zero_mul, zero_mul]
    · change F.eval (u 2) = 0
      apply hzero (P 2)
      · have h₁ := (hs₁.trans (hp' (by decide : (1 : Fin 3) < 2)))
        exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (hs.trans h₁))) (sub_pos.mpr h₁))
          (sub_neg.mpr hL)
      · exact mul_pos (sub_pos.mpr (hD.trans hD₂)) (sub_pos.mpr hD₂)
      · rw [sub_self, mul_zero, zero_mul]
  obtain ⟨σ, δ, hf⟩ := lastWordCayley_real_residual_factor_nonneg (T := 0) N.amp_pos hp'
    le_rfl hP₀ (by simpa only [neg_zero] using hhF) hroot
  simp only [neg_zero] at hf
  refine ⟨⟨σ, δ, hf, ?_⟩⟩
  have hW := directResidual_recover_width (lastWordCayleyCoordinate_pos A (P 0))
    (lastWordCayleyCoordinate_pos A (P 1)) (lastWordCayleyCoordinate_pos A (P 2))
    (lastWordCayleyCoordinate_pos A 0) hf
    (by simpa only [lastWordCayleyFrequency_coordinate] using N.spectrum)
  have hA : h⁻¹ - h = A := by
    have hf' := lastWordCayleyFrequency_coordinate A 0
    change A + h - h⁻¹ = 0 at hf'
    linarith only [hf']
  exact hW.trans (congrArg (fun z : ℝ ↦ C ((1 + k) ^ 2 * u 0 * u 1 * u 2 * h) *
    directResidualWidthShape A z δ σ) hA)

end SPR.N7
