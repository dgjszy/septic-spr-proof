import SPR.N7.ProperZeroSaturatedPencil
import Mathlib.Analysis.Polynomial.Basic

/-!
# Exclusion of saturation at the upper even end

The two outer contacts and the intervening negative-positive pair
would force the negative square-root branch at both reference poles.
Their monic even pencil has one root before, one inside, and one after
the contact block. The signed comparison contradicts the actual signs
of the reference quotient.
-/

namespace SPR.N7

open Polynomial Set Filter SPR.General SPR.General.RadiusBound

noncomputable section

/-- The upper even end cannot realize two outer contacts and a middle
pair in its three cells with the required alternating heights. -/
theorem ProperZeroReference.no_saturated_upper_even {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) (a : Fin 4 → ℝ[X]) (w l : Fin 4 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i)))
    (hpos : (w 0) ^ 2 < h.poles.even 0 ∧ h.poles.even 0 < (w 1) ^ 2 ∧
      (w 1) ^ 2 < (w 2) ^ 2 ∧ (w 2) ^ 2 < h.poles.odd 0 ∧
      h.poles.odd 1 < (w 3) ^ 2)
    (hsgn : 0 < l 0 ∧ l 1 < 0 ∧ 0 < l 2 ∧ l 3 < 0) : False := by
  let e := h.poles.even 0
  let f := h.poles.even 1
  let d₀ := h.poles.odd 0
  let d₁ := h.poles.odd 1
  let x (i : Fin 4) := (w i) ^ 2
  change x 0 < e ∧ e < x 1 ∧ x 1 < x 2 ∧ x 2 < d₀ ∧ d₁ < x 3 at hpos
  obtain ⟨hxe, hex, hx12, hxd, hdx⟩ := hpos
  have hed : e < d₀ := h.poles.even_before_odd 0 0 (by decide)
  have hdf : d₀ < f := h.poles.odd_before_even 0 1 (by decide)
  have hfd : f < d₁ := h.poles.even_before_odd 1 1 (by decide)
  have hef : e < f := hed.trans hdf
  have hdd : d₀ < d₁ := hdf.trans hfd
  let C₀ := polePencil e f
  let D := -oddAxis c
  let A := parityCorner K true false
  let J := parityCorner K true true
  let W := evenPencil A
  have hA : K.Contains A := parityCorner_mem K true false
  have hJ : K.Contains J := parityCorner_mem K true true
  have hJA : evenAxis J = evenAxis A := by
    dsimp only [A, J]
    rw [evenAxis_parityCorner, evenAxis_parityCorner]
  have hC : nodeProduct h.poles.even = C₀ := by
    rw [nodeProduct, Fin.prod_univ_two]
    rfl
  have hF : evenAxis c = C (c.coeff 4) * C₀ := h.even_factor.trans (by rw [hC])
  have hCeval (z : ℝ) : C₀.eval z = (z - e) * (z - f) := by simp [C₀, polePencil]
  have hG (i : Fin 4) : 0 < (oddAxis c).eval (x i) := by
    rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
    fin_cases i
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hxe.trans hed))
        (sub_neg.mpr (hxe.trans (hed.trans hdd)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx12.trans hxd))
        (sub_neg.mpr (hx12.trans (hxd.trans hdd)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hxd) (sub_neg.mpr (hxd.trans hdd))
    · exact mul_pos (sub_pos.mpr (hdd.trans hdx)) (sub_pos.mpr hdx)
  have hC₀ : 0 < C₀.eval (x 0) := by
    rw [hCeval]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hxe) (sub_neg.mpr (hxe.trans hef))
  have hC₁ : C₀.eval (x 1) < 0 := by
    rw [hCeval]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hex) (sub_neg.mpr (hx12.trans (hxd.trans hdf)))
  have hC₂ : C₀.eval (x 2) < 0 := by
    rw [hCeval]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hex.trans hx12)) (sub_neg.mpr (hxd.trans hdf))
  have hC₃ : 0 < C₀.eval (x 3) := by
    rw [hCeval]
    exact mul_pos (sub_pos.mpr (hef.trans (hfd.trans hdx))) (sub_pos.mpr (hfd.trans hdx))
  have hzeroA (i : Fin 4) (hi : 0 < C₀.eval (x i)) :
      (properZeroSpectrum c A).eval (x i) = 0 := by
    have hFp : 0 < (evenAxis c).eval (x i) := by
      rw [hF, eval_C_mul]
      exact mul_pos h.even_scale_pos hi
    have hh := (h.contact_corner_axes (ha i) (hw i) (hl i)).2.2.2.2
    change (properZeroSpectrum c (parityCorner K (decide (0 < (oddAxis c).eval (x i)))
      (decide ((evenAxis c).eval (x i) < 0)))).eval (x i) = 0 at hh
    simpa only [decide_eq_true (hG i), decide_eq_false_iff_not.mpr hFp.not_gt] using hh
  have hzeroJ (i : Fin 4) (hi : C₀.eval (x i) < 0) :
      (properZeroSpectrum c J).eval (x i) = 0 := by
    have hFn : (evenAxis c).eval (x i) < 0 := by
      rw [hF, eval_C_mul]
      exact mul_neg_of_pos_of_neg h.even_scale_pos hi
    have hh := (h.contact_corner_axes (ha i) (hw i) (hl i)).2.2.2.2
    change (properZeroSpectrum c (parityCorner K (decide (0 < (oddAxis c).eval (x i)))
      (decide ((evenAxis c).eval (x i) < 0)))).eval (x i) = 0 at hh
    simpa only [decide_eq_true (hG i), decide_eq_true hFn] using hh
  have hread (i : Fin 4) : W.eval (x i) = (c.coeff 4 / A.coeff 6) * l i * C₀.eval (x i) := by
    have hh := h.evenPencil_at_contact (ha i) (hw i) (hl i)
    change (evenPencil (parityCorner K (decide (0 < (oddAxis c).eval (x i))) false)).eval
      (x i) / (nodeProduct h.poles.even).eval (x i) =
      c.coeff 4 / (parityCorner K (decide (0 < (oddAxis c).eval (x i))) false).coeff 6 * l i at hh
    rw [decide_eq_true (hG i), hC] at hh
    have hf := (h.contact_corner_axes (ha i) (hw i) (hl i)).1
    exact (div_eq_iff (fun he ↦ hf (by rw [hF, eval_C_mul, he, mul_zero]))).mp hh
  have hscale := div_pos h.even_scale_pos (h.denominator_six_pos hA)
  have hW₀ : 0 < W.eval (x 0) := by
    rw [hread]
    exact mul_pos (mul_pos hscale hsgn.1) hC₀
  have hW₁ : 0 < W.eval (x 1) := by
    rw [hread]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hscale hsgn.2.1) hC₁
  have hW₂ : W.eval (x 2) < 0 := by
    rw [hread]
    exact mul_neg_of_pos_of_neg (mul_pos hscale hsgn.2.2.1) hC₂
  have hW₃ : W.eval (x 3) < 0 := by
    rw [hread]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hscale hsgn.2.2.2) hC₃
  have hW := evenPencil_monic_degree h.stable hA
  have hWd : 0 < W.degree := by
    change 0 < (evenPencil A).degree
    rw [degree_eq_natDegree hW.1.ne_zero, hW.2]
    decide
  have hWlc : 0 ≤ W.leadingCoeff := by
    change 0 ≤ (evenPencil A).leadingCoeff
    rw [hW.1.leadingCoeff]
    norm_num
  have hinf := W.tendsto_atTop_of_leadingCoeff_nonneg hWd hWlc
  have hlarge : ∃ y : ℝ, x 3 < y ∧ 0 < W.eval y := by
    exact ((eventually_gt_atTop (x 3)).and (hinf.eventually_gt_atTop 0)).exists
  obtain ⟨z₀, hz₀, hz₀W⟩ := exists_root_between (sq_pos_of_pos (hw 0))
    (mul_neg_of_neg_of_pos (evenPencil_at_zero_neg h.stable hA) hW₀)
  obtain ⟨z₁, hz₁, hz₁W⟩ := exists_root_between hx12 (mul_neg_of_pos_of_neg hW₁ hW₂)
  obtain ⟨y, hxy, hyW⟩ := hlarge
  obtain ⟨z₂, hz₂, hz₂W⟩ := exists_root_between hxy (mul_neg_of_neg_of_pos hW₃ hyW)
  let ts : Fin 5 → ℝ := ![z₀, e, z₁, f, z₂]
  have hts : StrictMono ts := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact hz₀.2.trans hxe
    · exact hex.trans hz₁.1
    · exact hz₁.2.trans (hxd.trans hdf)
    · exact hfd.trans (hdx.trans hz₂.1)
  have hts₀ (i : Fin 5) : 0 < ts i := hz₀.1.trans_le (hts.monotone (Fin.zero_le i))
  let roots : Fin 3 → ℝ := ![z₀, z₁, z₂]
  have hr : StrictMono roots := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact hz₀.2.trans (hxe.trans (hex.trans hz₁.1))
    · exact hz₁.2.trans (hxd.trans (hdd.trans (hdx.trans hz₂.1)))
  have hWfac : W = (X - C (ts 0)) * (X - C (ts 2)) * (X - C (ts 4)) := by
    have hroot (j : Fin 3) : W.eval (roots j) = 0 := by
      fin_cases j
      · exact hz₀W
      · exact hz₁W
      · exact hz₂W
    have heq := factor_of_distinct_roots hW.1.ne_zero hW.2.le roots hr.injective hroot
    rw [hW.1.leadingCoeff, C_1, one_mul, Fin.prod_univ_three] at heq
    exact heq
  have heqprod (z : ℝ) : ((z - x 0) * (z - x 3)) * ((z - x 1) * (z - x 2)) =
      (z - x 0) * (z - x 1) * (z - x 2) * (z - x 3) := by ring
  have hsign (z : ℝ) (hz : z ∈ ({ts 1, ts 3} : Set ℝ)) :
      0 ≤ (-1 : ℝ) * (((z - x 0) * (z - x 3)) * ((z - x 1) * (z - x 2))) := by
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxe.le)
            (sub_nonpos.mpr (hef.trans (hfd.trans hdx)).le))
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hex.le)
            (sub_nonpos.mpr (hex.trans hx12).le))))
    · rw [Set.mem_singleton_iff.mp hz]
      exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hxe.trans hef).le)
            (sub_nonpos.mpr (hfd.trans hdx).le))
          (mul_nonneg (sub_nonneg.mpr (hx12.trans (hxd.trans hdf)).le)
            (sub_nonneg.mpr (hxd.trans hdf).le)))
  have h₀ : 0 < (ts 0 - x 0) * (ts 0 - x 1) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hz₀.2)
      (sub_neg.mpr (hz₀.2.trans (hxe.trans hex)))
  have h₂ : 0 < (ts 2 - x 0) * (ts 2 - x 1) :=
    mul_pos (sub_pos.mpr (hxe.trans (hex.trans hz₁.1))) (sub_pos.mpr hz₁.1)
  have h₄ : 0 < (ts 4 - x 0) * (ts 4 - x 1) :=
    mul_pos (sub_pos.mpr (hxe.trans (hef.trans (hfd.trans (hdx.trans hz₂.1)))))
      (sub_pos.mpr (hx12.trans (hxd.trans (hdd.trans (hdx.trans hz₂.1)))))
  have hcontr := h.saturated_even_ratio_comparison hA hA hJ rfl hJA
    (sq_pos_of_pos (hw 0)) (sq_pos_of_pos (hw 3)) (sq_pos_of_pos (hw 1)) (sq_pos_of_pos (hw 2))
    (hxe.trans (hef.trans (hfd.trans hdx))).ne hx12.ne
    (hzeroA 0 hC₀) (hzeroA 3 hC₃) (hzeroJ 1 hC₁) (hzeroJ 2 hC₂)
    hts hts₀ rfl rfl hWfac (sq_nonneg (w 0)) (sq_nonneg (w 1)) h₀ h₂ h₄
    ((hxd.trans hdd).trans hdx) (hex.trans hx12).ne' (hef.trans (hfd.trans hdx)).ne'
    (hxd.trans hdf).ne (hfd.trans hdx).ne' heqprod hsign (by norm_num)
  have hneg₂ : D.eval (x 2) < 0 := by simpa only [D, eval_neg] using neg_neg_of_pos (hG 2)
  have hneg₃ : D.eval (x 3) < 0 := by simpa only [D, eval_neg] using neg_neg_of_pos (hG 3)
  have h₂pos : 0 < D.eval (x 2) / C₀.eval (x 2) := div_pos_of_neg_of_neg hneg₂ hC₂
  have h₃neg : D.eval (x 3) / C₀.eval (x 3) < 0 := div_neg_of_neg_of_pos hneg₃ hC₃
  change 0 < (-1 : ℝ) * (D.eval (x 2) / C₀.eval (x 2) -
    D.eval (x 3) / C₀.eval (x 3)) at hcontr
  linarith

end

end SPR.N7
