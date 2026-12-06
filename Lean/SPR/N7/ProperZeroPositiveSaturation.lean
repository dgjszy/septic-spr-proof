import SPR.N7.ProperZeroSaturatedPencil

/-!
# Exclusion of the two saturated cells at the lower even end

The two negative-odd-axis cells cannot each contain a negative-positive
pair. Their actual spectra share the same lower even end, and their
two double factors force the positive square-root branch at both
reference poles.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- The two cells with negative reference odd axis do not both contain
a pair of consecutive alternating heights. The positions and heights
are on four actual original members of the same stable box. -/
theorem ProperZeroReference.no_two_lower_even_pairs {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) (a : Fin 4 → ℝ[X]) (w l : Fin 4 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i)))
    (hpos : h.poles.odd 0 < (w 0) ^ 2 ∧ (w 0) ^ 2 < (w 1) ^ 2 ∧
      (w 1) ^ 2 < h.poles.even 1 ∧ h.poles.even 1 < (w 2) ^ 2 ∧
      (w 2) ^ 2 < (w 3) ^ 2 ∧ (w 3) ^ 2 < h.poles.odd 1)
    (hsgn : l 0 < 0 ∧ 0 < l 1 ∧ l 2 < 0 ∧ 0 < l 3) : False := by
  let e := h.poles.even 0
  let f := h.poles.even 1
  let d₀ := h.poles.odd 0
  let d₁ := h.poles.odd 1
  let x (i : Fin 4) := (w i) ^ 2
  change d₀ < x 0 ∧ x 0 < x 1 ∧ x 1 < f ∧ f < x 2 ∧ x 2 < x 3 ∧ x 3 < d₁ at hpos
  obtain ⟨hdx, hx01, hx1f, hfx2, hx23, hxd⟩ := hpos
  have he₀ : 0 < e := h.poles.even_pos 0
  have hed : e < d₀ := h.poles.even_before_odd 0 0 (by decide)
  have hdf : d₀ < f := h.poles.odd_before_even 0 1 (by decide)
  have hef : e < f := hed.trans hdf
  have hxE (i : Fin 4) : e < x i := by
    fin_cases i
    · exact hed.trans hdx
    · exact hed.trans (hdx.trans hx01)
    · exact hef.trans hfx2
    · exact hef.trans (hfx2.trans hx23)
  have hxD (i : Fin 4) : d₀ < x i ∧ x i < d₁ := by
    fin_cases i
    · exact ⟨hdx, hx01.trans (hx1f.trans (hfx2.trans (hx23.trans hxd)))⟩
    · exact ⟨hdx.trans hx01, hx1f.trans (hfx2.trans (hx23.trans hxd))⟩
    · exact ⟨hdf.trans hfx2, hx23.trans hxd⟩
    · exact ⟨hdf.trans (hfx2.trans hx23), hxd⟩
  let C₀ := polePencil e f
  let D := -oddAxis c
  let aLower := parityCorner K false false
  let W := evenPencil aLower
  let Q := properZeroSpectrum c aLower
  let B := properZeroSpectrum c (parityCorner K false true)
  let H := aLower.coeff 6
  have haLower : K.Contains aLower := parityCorner_mem K false false
  have hH : 0 < H := h.denominator_six_pos haLower
  have hC : nodeProduct h.poles.even = C₀ := by
    rw [nodeProduct, Fin.prod_univ_two]
    rfl
  have hF : evenAxis c = C (c.coeff 4) * C₀ := h.even_factor.trans (by rw [hC])
  have hCeval (z : ℝ) : C₀.eval z = (z - e) * (z - f) := by simp [C₀, polePencil]
  have hG (i : Fin 4) : (oddAxis c).eval (x i) < 0 := by
    rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hxD i).1) (sub_neg.mpr (hxD i).2)
  have hcL (i : Fin 4) (hi : x i < f) : C₀.eval (x i) < 0 := by
    rw [hCeval]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hxE i)) (sub_neg.mpr hi)
  have hcR (i : Fin 4) (hi : f < x i) : 0 < C₀.eval (x i) := by
    rw [hCeval]
    exact mul_pos (sub_pos.mpr (hxE i)) (sub_pos.mpr hi)
  have hFn (i : Fin 4) (hi : x i < f) : (evenAxis c).eval (x i) < 0 := by
    rw [hF, eval_C_mul]
    exact mul_neg_of_pos_of_neg h.even_scale_pos (hcL i hi)
  have hFp (i : Fin 4) (hi : f < x i) : 0 < (evenAxis c).eval (x i) := by
    rw [hF, eval_C_mul]
    exact mul_pos h.even_scale_pos (hcR i hi)
  have hzeroB (i : Fin 4) (hi : x i < f) : B.eval (x i) = 0 := by
    have hh := (h.contact_corner_axes (ha i) (hw i) (hl i)).2.2.2.2
    change (properZeroSpectrum c (parityCorner K (decide (0 < (oddAxis c).eval (x i)))
      (decide ((evenAxis c).eval (x i) < 0)))).eval (x i) = 0 at hh
    simpa only [decide_eq_false_iff_not.mpr (hG i).not_gt, decide_eq_true (hFn i hi)] using hh
  have hzeroQ (i : Fin 4) (hi : f < x i) : Q.eval (x i) = 0 := by
    have hh := (h.contact_corner_axes (ha i) (hw i) (hl i)).2.2.2.2
    change (properZeroSpectrum c (parityCorner K (decide (0 < (oddAxis c).eval (x i)))
      (decide ((evenAxis c).eval (x i) < 0)))).eval (x i) = 0 at hh
    simpa only [decide_eq_false_iff_not.mpr (hG i).not_gt,
      decide_eq_false_iff_not.mpr (hFp i hi).not_gt] using hh
  have hread (i : Fin 4) : W.eval (x i) = (c.coeff 4 / H) * l i * C₀.eval (x i) := by
    have hh := h.evenPencil_at_contact (ha i) (hw i) (hl i)
    change (evenPencil (parityCorner K (decide (0 < (oddAxis c).eval (x i))) false)).eval
      (x i) / (nodeProduct h.poles.even).eval (x i) =
      c.coeff 4 / (parityCorner K (decide (0 < (oddAxis c).eval (x i))) false).coeff 6 * l i at hh
    rw [decide_eq_false_iff_not.mpr (hG i).not_gt, hC] at hh
    have hf := (h.contact_corner_axes (ha i) (hw i) (hl i)).1
    exact (div_eq_iff (fun he ↦ hf (by rw [hF, eval_C_mul, he, mul_zero]))).mp hh
  have hκ := div_pos h.even_scale_pos hH
  have hW0 : W.eval 0 < 0 := evenPencil_at_zero_neg h.stable haLower
  have hWe : 0 < W.eval e := by
    have hres := h.evenPencil_residue_neg haLower (0 : Fin (5 / 2))
    change W.eval e / (nodeProduct h.poles.even).derivative.eval e < 0 at hres
    rw [hC] at hres
    have hder : C₀.derivative.eval e = e - f := by
      simp [C₀, polePencil, derivative_mul]
    rw [hder] at hres
    rcases div_neg_iff.mp hres with hl | hl
    · exact hl.1
    · exact (sub_neg.mpr hef).not_gt hl.2 |>.elim
  have hW₀ : 0 < W.eval (x 0) := by
    rw [hread]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hκ hsgn.1)
      (hcL 0 (hx01.trans hx1f))
  have hW₁ : W.eval (x 1) < 0 := by
    rw [hread]
    exact mul_neg_of_pos_of_neg (mul_pos hκ hsgn.2.1) (hcL 1 hx1f)
  have hW₂ : W.eval (x 2) < 0 := by
    rw [hread]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hκ hsgn.2.2.1) (hcR 2 hfx2)
  have hW₃ : 0 < W.eval (x 3) := by
    rw [hread]
    exact mul_pos (mul_pos hκ hsgn.2.2.2) (hcR 3 (hfx2.trans hx23))
  obtain ⟨z₀, hz₀, hroot₀⟩ := exists_root_between he₀ (mul_neg_of_neg_of_pos hW0 hWe)
  obtain ⟨z₁, hz₁, hroot₁⟩ := exists_root_between hx01 (mul_neg_of_pos_of_neg hW₀ hW₁)
  obtain ⟨z₂, hz₂, hroot₂⟩ := exists_root_between hx23 (mul_neg_of_neg_of_pos hW₂ hW₃)
  let ts : Fin 5 → ℝ := ![z₀, e, z₁, f, z₂]
  have hts : StrictMono ts := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact hz₀.2
    · exact (hxE 0).trans hz₁.1
    · exact hz₁.2.trans hx1f
    · exact hfx2.trans hz₂.1
  have hts₀ (i : Fin 5) : 0 < ts i :=
    hz₀.1.trans_le (hts.monotone (Fin.zero_le i))
  let roots : Fin 3 → ℝ := ![z₀, z₁, z₂]
  have hr : StrictMono roots := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact hz₀.2.trans ((hxE 0).trans hz₁.1)
    · exact hz₁.2.trans (hx1f.trans (hfx2.trans hz₂.1))
  have hW := evenPencil_monic_degree h.stable haLower
  have hWfac : W = (X - C z₀) * (X - C z₁) * (X - C z₂) := by
    have hroot (j : Fin 3) : W.eval (roots j) = 0 := by
      fin_cases j
      · exact hroot₀
      · exact hroot₁
      · exact hroot₂
    have hf := factor_of_distinct_roots hW.1.ne_zero hW.2.le roots hr.injective hroot
    rw [hW.1.leadingCoeff, C_1, one_mul, Fin.prod_univ_three] at hf
    exact hf
  have hJA : evenAxis (parityCorner K false true) = evenAxis aLower := by
    dsimp only [aLower]
    rw [evenAxis_parityCorner, evenAxis_parityCorner]
  have heqprod (z : ℝ) : ((z - x 0) * (z - x 1)) * ((z - x 2) * (z - x 3)) =
      (z - x 1) * (z - x 2) * (z - x 0) * (z - x 3) := by ring
  have hsign (z : ℝ) (hz : z ∈ ({ts 1, ts 3} : Set ℝ)) :
      0 ≤ (1 : ℝ) * (((z - x 0) * (z - x 1)) * ((z - x 2) * (z - x 3))) := by
    apply mul_nonneg zero_le_one
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hxE 0).le) (sub_nonpos.mpr (hxE 1).le))
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hxE 2).le) (sub_nonpos.mpr (hxE 3).le))
    · rw [Set.mem_singleton_iff.mp hz]
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hx01.trans hx1f).le) (sub_nonneg.mpr hx1f.le))
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hfx2.le)
          (sub_nonpos.mpr (hfx2.trans hx23).le))
  have hDpos₀ : 0 < D.eval (x 0) := by simpa only [D, eval_neg] using neg_pos.mpr (hG 0)
  have hDpos₃ : 0 < D.eval (x 3) := by simpa only [D, eval_neg] using neg_pos.mpr (hG 3)
  have hF₀ : 0 < (ts 0 - x 1) * (ts 0 - x 2) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (hz₀.2.trans (hxE 1)))
      (sub_neg.mpr (hz₀.2.trans (hxE 2)))
  have hF₂ : 0 < (ts 2 - x 1) * (ts 2 - x 2) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hz₁.2)
      (sub_neg.mpr (hz₁.2.trans (hx1f.trans hfx2)))
  have hF₄ : 0 < (ts 4 - x 1) * (ts 4 - x 2) :=
    mul_pos (sub_pos.mpr (hx1f.trans (hfx2.trans hz₂.1))) (sub_pos.mpr hz₂.1)
  have hcontr := h.saturated_even_ratio_comparison haLower
    (parityCorner_mem K false true) haLower hJA rfl
    (sq_pos_of_pos (hw 0)) (sq_pos_of_pos (hw 1)) (sq_pos_of_pos (hw 2)) (sq_pos_of_pos (hw 3))
    hx01.ne hx23.ne (hzeroB 0 (hx01.trans hx1f)) (hzeroB 1 hx1f)
    (hzeroQ 2 hfx2) (hzeroQ 3 (hfx2.trans hx23))
    hts hts₀ rfl rfl hWfac (sq_nonneg (w 1)) (sq_nonneg (w 2)) hF₀ hF₂ hF₄
    (hx01.trans (hx1f.trans (hfx2.trans hx23)))
    (hxE 0).ne' (hxE 3).ne' (hx01.trans hx1f).ne (hfx2.trans hx23).ne' heqprod hsign
    (by norm_num)
  have hn : D.eval (x 0) / C₀.eval (x 0) < 0 :=
    div_neg_of_pos_of_neg hDpos₀ (hcL 0 (hx01.trans hx1f))
  have hp : 0 < D.eval (x 3) / C₀.eval (x 3) :=
    div_pos hDpos₃ (hcR 3 (hfx2.trans hx23))
  change 0 < (1 : ℝ) * (D.eval (x 0) / C₀.eval (x 0) -
    D.eval (x 3) / C₀.eval (x 3)) at hcontr
  linarith

end

end SPR.N7
