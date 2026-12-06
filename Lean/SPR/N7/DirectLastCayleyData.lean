import SPR.N7.DirectLastNormalizedChart
import SPR.N7.DirectResidualSheetRatio

/-!
# The genuine Cayley data in the positive cubic-width branch

The scaling preserves all original event positions. Their two
squares, together with the one negative physical width root,
supply all the roots used in the six-factor representation.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- Data retaining the same actual chart and its ordinary width. -/
structure DirectLastCayleyData {K : Box 7} {b : ℝ[X]} {Q : DirectLastSpectra K b}
    (N : DirectLastNormalizedChart Q) where
  T : ℝ
  T_pos : 0 < T
  σ : ℝ
  δ : ℝ
  δ_pos : 0 < δ
  discriminant : σ ^ 2 < 4 * δ
  factor :
    let u := fun i ↦ lastWordCayleyCoordinate N.center (Q.p i / N.scale)
    let x := fun i ↦ Q.x i / N.scale
    let r := lastWordCayleyCoordinate N.center (-T)
    lastWordCayleySextic N.center (x 0) (x 1) (x 4) (x 5) (x 6) N.amp =
      C (-(1 + N.amp)) * ((X - C (u 0)) * (X - C (u 1)) * (X - C (u 2))) *
        ((X - C r) * lastWordCayleyQuadratic σ δ)
  width :
    let u := fun i ↦ lastWordCayleyCoordinate N.center (Q.p i / N.scale)
    let r := lastWordCayleyCoordinate N.center (-T)
    N.width = C ((1 + N.amp) ^ 2 * u 0 * u 1 * u 2 * r) *
      directResidualWidthShape N.center (r⁻¹ - r) δ σ

/-- The actual positive cubic width gives the true real factor and
forces the remaining quadratic to have negative discriminant. -/
theorem DirectLastNormalizedChart.cayley_data {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q)
    (h₃ : 0 < N.width.coeff 3) : Nonempty (DirectLastCayleyData N) := by
  let x := fun i ↦ Q.x i / N.scale
  let p := fun i ↦ Q.p i / N.scale
  let A := N.center
  let k := N.amp
  let W := N.width
  have hx : StrictMono x := fun _ _ hij ↦ div_lt_div_of_pos_right (Q.x_order hij) N.scale_pos
  have hp : StrictMono p := fun _ _ hij ↦ div_lt_div_of_pos_right (Q.p_order hij) N.scale_pos
  have hp₀ : 0 < p 0 := div_pos Q.p_pos N.scale_pos
  have hps : p 0 < x 0 := div_lt_div_of_pos_right Q.p_first N.scale_pos
  have hxp : x 1 < p 1 := div_lt_div_of_pos_right Q.first_p N.scale_pos
  have hpd : p 1 < x 4 := div_lt_div_of_pos_right Q.p_second N.scale_pos
  have hep : x 5 < p 2 := div_lt_div_of_pos_right Q.second_p N.scale_pos
  have hpf : p 2 < x 6 := div_lt_div_of_pos_right Q.p_last N.scale_pos
  let a := W.coeff 1 / W.coeff 3
  let b₀ := W.coeff 0 / W.coeff 3
  have ha : 0 ≤ a := div_nonneg (N.width_nonneg 1) h₃.le
  have hb₀ : 0 < b₀ := div_pos N.width_constant h₃
  obtain ⟨T, hT, hroot⟩ := lastWordWidthCubic_unique_negative ha hb₀
  have he₀ : lastWordWidthCubic a b₀ (-T) = 0 := (hroot (-T)).mpr rfl
  have hW := lastWord_width_cubic_readout N.width_degree N.width_quadratic h₃
  have hWT : W.eval (-T) = 0 := by
    change N.width.eval (-T) = 0
    rw [hW]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
    change W.coeff 3 * lastWordWidthCubic a b₀ (-T) = 0
    rw [he₀, mul_zero]
  let u := fun i ↦ lastWordCayleyCoordinate A (p i)
  let r := lastWordCayleyCoordinate A (-T)
  have hre : lastWordCayleyFrequency A r = -T := lastWordCayleyFrequency_coordinate _ _
  have hue (i : Fin 3) : lastWordCayleyFrequency A (u i) = p i :=
    lastWordCayleyFrequency_coordinate _ _
  have hr := lastWordCayleyCoordinate_pos A (-T)
  have hu (i : Fin 3) := lastWordCayleyCoordinate_pos A (p i)
  let F := lastWordCayleySextic A (x 0) (x 1) (x 4) (x 5) (x 6) k
  have hzero (t : ℝ) (hP : 0 < -(t - x 0) * (t - x 1) * (t - x 6))
      (hD : 0 < (t - x 4) * (t - x 5))
      (hW : (p 0 - t) * (p 1 - t) * (p 2 - t) * W.eval t = 0) :
      F.eval (lastWordCayleyCoordinate A t) = 0 := by
    have he := N.spectrum t
    change ((t - x 0) * (t - x 1) * (t - x 6)) ^ 2 -
      ((t - x 4) * (t - x 5)) ^ 2 * (k ^ 2 * ((t - A) ^ 2 + 4)) = _ at he
    rw [hW] at he
    exact (lastWordCayleySextic_contact N.amp_pos hP hD (sub_eq_zero.mp he)).1
  have hs (t : ℝ) (h : t < x 0)
      (hW : (p 0 - t) * (p 1 - t) * (p 2 - t) * W.eval t = 0) :
      F.eval (lastWordCayleyCoordinate A t) = 0 := by
    have hh : 0 < -(t - x 0) * (t - x 1) * (t - x 6) :=
      mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (neg_pos.mpr (sub_neg.mpr h))
          (sub_neg.mpr (h.trans (hx (by decide : (0 : Fin 7) < 1)))))
        (sub_neg.mpr (h.trans (hx (by decide : (0 : Fin 7) < 6))))
    have hD : 0 < (t - x 4) * (t - x 5) := mul_pos_of_neg_of_neg
      (sub_neg.mpr (h.trans (hx (by decide : (0 : Fin 7) < 4))))
      (sub_neg.mpr (h.trans (hx (by decide : (0 : Fin 7) < 5))))
    exact hzero t hh hD hW
  have hrF : F.eval r = 0 := hs (-T) ((neg_lt_zero.mpr hT).trans (hp₀.trans hps))
    (by rw [hWT, mul_zero])
  have hUF (i : Fin 3) : F.eval (u i) = 0 := by
    fin_cases i
    · exact hs (p 0) hps (by simp)
    · apply hzero
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos
            (neg_neg_of_pos (sub_pos.mpr ((hx (by decide : (0 : Fin 7) < 1)).trans hxp)))
            (sub_pos.mpr hxp))
          (sub_neg.mpr (hpd.trans (hx (by decide : (4 : Fin 7) < 6))))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hpd)
          (sub_neg.mpr (hpd.trans (hx (by decide : (4 : Fin 7) < 5))))
      · simp
    · have hp₂ : x 1 < p 2 := hxp.trans (hp (by decide : (1 : Fin 3) < 2))
      apply hzero
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos
            (neg_neg_of_pos (sub_pos.mpr ((hx (by decide : (0 : Fin 7) < 1)).trans hp₂)))
            (sub_pos.mpr hp₂))
          (sub_neg.mpr hpf)
      · exact mul_pos (sub_pos.mpr ((hx (by decide : (4 : Fin 7) < 5)).trans hep)) (sub_pos.mpr hep)
      · simp
  obtain ⟨σ, δ, hf⟩ := lastWordCayley_real_residual_factor N.amp_pos hp hT hp₀ hrF hUF
  have hW' := directResidual_recover_width (hu 0) (hu 1) (hu 2) hr hf (by
    intro t
    rw [hue, hue, hue]
    exact N.spectrum t)
  have hμ : 0 < (1 + k) ^ 2 * u 0 * u 1 * u 2 * r := by
    have hk := N.amp_pos
    positivity [hu 0, hu 1, hu 2]
  obtain ⟨hδ, hdisc⟩ := directResidual_conjugate_from_width hr hT hμ h₃ ha he₀ hre
    (hW'.symm.trans hW)
  exact ⟨⟨T, hT, σ, δ, hδ, hdisc, hf, hW'⟩⟩

end SPR.N7
