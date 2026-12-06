import SPR.N7.ProperZeroSaturatedPencil
import Mathlib.Analysis.Polynomial.Basic

/-!
# The paired and wraparound saturation obstructions

The quadrature comparison only requires pole identities, cubic signs, and the
order of four double roots. Both layouts are therefore available in the
original squared-frequency coordinate and its reciprocal.
-/

namespace SPR.N7

open Polynomial Set Filter SPR.General SPR.General.RadiusBound

noncomputable section

private theorem cubic_of_roots {W : ℝ[X]} (hm : W.Monic) (hd : W.natDegree = 3)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : W.eval a = 0) (hb : W.eval b = 0) (hc : W.eval c = 0) :
    W = (X - C a) * (X - C b) * (X - C c) := by
  let r : Fin 3 → ℝ := ![a, b, c]
  have hr : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact hab
    · exact hbc
  have hz (i : Fin 3) : W.eval (r i) = 0 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have heq := factor_of_distinct_roots hm.ne_zero hd.le r hr.injective hz
  rw [hm.leadingCoeff, C_1, one_mul, Fin.prod_univ_three] at heq
  exact heq

private theorem strict_five {a b c d e : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    StrictMono (![a, b, c, d, e] : Fin 5 → ℝ) := by
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  fin_cases i
  · exact hab
  · exact hbc
  · exact hcd
  · exact hde

/-- The positive square-root branch excludes one negative-positive height pair
in each of the two cells following the first pole. -/
theorem SaturatedPencilData.no_paired_layout {e f H : ℝ} {D W P R : ℝ[X]}
    (h : SaturatedPencilData e f D W P R H)
    (hm : W.Monic) (hd : W.natDegree = 3) {a b c d : ℝ}
    (he : 0 < e) (hea : e < a) (hab : a < b) (hbf : b < f)
    (hfc : f < c) (hcd : c < d)
    (hW0 : W.eval 0 < 0) (hWe : 0 < W.eval e)
    (hWa : 0 < W.eval a) (hWb : W.eval b < 0)
    (hWc : W.eval c < 0) (hWd : 0 < W.eval d)
    (hDa : 0 < D.eval a) (hDd : 0 < D.eval d)
    (hPa : P.eval a = 0) (hPb : P.eval b = 0)
    (hRc : R.eval c = 0) (hRd : R.eval d = 0) : False := by
  obtain ⟨r, hr, hrW⟩ := exists_root_between he (mul_neg_of_neg_of_pos hW0 hWe)
  obtain ⟨s, hs, hsW⟩ := exists_root_between hab (mul_neg_of_pos_of_neg hWa hWb)
  obtain ⟨t, ht, htW⟩ := exists_root_between hcd (mul_neg_of_neg_of_pos hWc hWd)
  let z : Fin 5 → ℝ := ![r, e, s, f, t]
  have hz : StrictMono z := strict_five hr.2 (hea.trans hs.1) (hs.2.trans hbf) (hfc.trans ht.1)
  have hzpos (i : Fin 5) : 0 < z i := hr.1.trans_le (hz.monotone (Fin.zero_le i))
  have hfactor := cubic_of_roots hm hd (show r < s by linarith [hr.2, hs.1])
    (show s < t by linarith [hs.2, ht.1]) hrW hsW htW
  have hsign (x : ℝ) (hx : x ∈ ({z 1, z 3} : Set ℝ)) :
      0 ≤ (1 : ℝ) * (((x - a) * (x - b)) * ((x - c) * (x - d))) := by
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · change x = e at hx
      subst x
      exact mul_nonneg zero_le_one (mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
    · have hx' : x = f := Set.mem_singleton_iff.mp hx
      subst x
      exact mul_nonneg zero_le_one (mul_nonneg
        (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
  have hc₀ : 0 < (z 0 - b) * (z 0 - c) := by
    change 0 < (r - b) * (r - c)
    exact mul_pos_of_neg_of_neg (by linarith [hr.2]) (by linarith [hr.2])
  have hc₂ : 0 < (z 2 - b) * (z 2 - c) := by
    change 0 < (s - b) * (s - c)
    exact mul_pos_of_neg_of_neg (by linarith [hs.2]) (by linarith [hs.2])
  have hc₄ : 0 < (z 4 - b) * (z 4 - c) := by
    change 0 < (t - b) * (t - c)
    exact mul_pos (by linarith [ht.1]) (by linarith [ht.1])
  have hcomp := h.ratio_comparison (by linarith : 0 < a) (by linarith : 0 < b)
    (by linarith : 0 < c) (by linarith : 0 < d) hab.ne hcd.ne hPa hPb hRc hRd
    hz hzpos rfl rfl hfactor (by linarith : 0 ≤ b) (by linarith : 0 ≤ c) hc₀ hc₂ hc₄
    (show a < d by linarith) (show a ≠ e by linarith) (show d ≠ e by linarith)
    (show a ≠ f by linarith) (show d ≠ f by linarith)
    (fun x ↦ by ring) hsign (by norm_num)
  have hCa : (polePencil e f).eval a < 0 := by
    simp only [polePencil, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hCd : 0 < (polePencil e f).eval d := by
    simp only [polePencil, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (by linarith) (by linarith)
  change 0 < (1 : ℝ) * (D.eval a / (polePencil e f).eval a -
    D.eval d / (polePencil e f).eval d) at hcomp
  linarith [div_neg_of_pos_of_neg hDa hCa, div_pos hDd hCd]

/-- The negative square-root branch excludes two outer heights and one
negative-positive height pair between the two poles. -/
theorem SaturatedPencilData.no_wrapped_layout {e f H : ℝ} {D W P R : ℝ[X]}
    (h : SaturatedPencilData e f D W P R H)
    (hm : W.Monic) (hd : W.natDegree = 3) {a b c d : ℝ}
    (ha : 0 < a) (hae : a < e) (heb : e < b) (hbc : b < c)
    (hcf : c < f) (hfd : f < d)
    (hW0 : W.eval 0 < 0) (hWa : 0 < W.eval a) (hWb : 0 < W.eval b)
    (hWc : W.eval c < 0) (hWd : W.eval d < 0)
    (hDc : D.eval c < 0) (hDd : D.eval d < 0)
    (hRa : R.eval a = 0) (hPb : P.eval b = 0)
    (hPc : P.eval c = 0) (hRd : R.eval d = 0) : False := by
  have hWdegree : 0 < W.degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    decide
  have hWlc : 0 ≤ W.leadingCoeff := by rw [hm.leadingCoeff]; exact zero_le_one
  have hinf := W.tendsto_atTop_of_leadingCoeff_nonneg hWdegree hWlc
  obtain ⟨v, hv, hvW⟩ := ((eventually_gt_atTop d).and (hinf.eventually_gt_atTop 0)).exists
  obtain ⟨r, hr, hrW⟩ := exists_root_between ha (mul_neg_of_neg_of_pos hW0 hWa)
  obtain ⟨s, hs, hsW⟩ := exists_root_between hbc (mul_neg_of_pos_of_neg hWb hWc)
  obtain ⟨t, ht, htW⟩ := exists_root_between hv (mul_neg_of_neg_of_pos hWd hvW)
  let z : Fin 5 → ℝ := ![r, e, s, f, t]
  have hz : StrictMono z := strict_five (hr.2.trans hae) (heb.trans hs.1)
    (hs.2.trans hcf) (hfd.trans ht.1)
  have hzpos (i : Fin 5) : 0 < z i := hr.1.trans_le (hz.monotone (Fin.zero_le i))
  have hfactor := cubic_of_roots hm hd (show r < s by linarith [hr.2, hs.1])
    (show s < t by linarith [hs.2, ht.1]) hrW hsW htW
  have hsign (x : ℝ) (hx : x ∈ ({z 1, z 3} : Set ℝ)) :
      0 ≤ (-1 : ℝ) * (((x - b) * (x - c)) * ((x - a) * (x - d))) := by
    apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · change x = e at hx
      subst x
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · have hx' : x = f := Set.mem_singleton_iff.mp hx
      subst x
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith) (by linarith))
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hc₀ : 0 < (z 0 - a) * (z 0 - b) := by
    change 0 < (r - a) * (r - b)
    exact mul_pos_of_neg_of_neg (by linarith [hr.2]) (by linarith [hr.2])
  have hc₂ : 0 < (z 2 - a) * (z 2 - b) := by
    change 0 < (s - a) * (s - b)
    exact mul_pos (by linarith [hs.1]) (by linarith [hs.1])
  have hc₄ : 0 < (z 4 - a) * (z 4 - b) := by
    change 0 < (t - a) * (t - b)
    exact mul_pos (by linarith [ht.1]) (by linarith [ht.1])
  have hcomp := h.ratio_comparison (by linarith : 0 < b) (by linarith : 0 < c)
    ha (by linarith : 0 < d) hbc.ne (show a ≠ d by linarith) hPb hPc hRa hRd
    hz hzpos rfl rfl hfactor ha.le (by linarith : 0 ≤ b) hc₀ hc₂ hc₄
    (show c < d by linarith) (show c ≠ e by linarith) (show d ≠ e by linarith)
    (show c ≠ f by linarith) (show d ≠ f by linarith)
    (fun x ↦ by ring) hsign (by norm_num)
  have hCc : (polePencil e f).eval c < 0 := by
    simp only [polePencil, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hCd : 0 < (polePencil e f).eval d := by
    simp only [polePencil, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (by linarith) (by linarith)
  change 0 < (-1 : ℝ) * (D.eval c / (polePencil e f).eval c -
    D.eval d / (polePencil e f).eval d) at hcomp
  linarith [div_pos_of_neg_of_neg hDc hCc, div_neg_of_neg_of_pos hDd hCd]

end

end SPR.N7
