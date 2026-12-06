import SPR.N7.LastWordEvenDistanceInterpolation
import SPR.N7.LastWordEvenSourceWindow

/-!
# The ordinary even width at the same three real source factors

The exact partial fraction decomposition retains the signed
residues of the actual cubic denominator. Ordinary nonnegative
coefficients order the two early masses.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- Both simple early poles have their true masses and the
nonnegative ordinary width orders them strictly. -/
theorem lastWordEven_width_residues {s a f : ℝ} {W : ℝ[X]}
    (hsa : s < a) (haf : a < f) (hd : W.natDegree ≤ 3)
    (hWs : 0 < W.eval s) (hWa : W.eval s ≤ W.eval a) (hWf : 0 < W.eval f) :
    let B := W.eval s / ((a - s) * (f - s))
    let A := W.eval a / ((a - s) * (f - a))
    let F := W.eval f / ((f - s) * (f - a))
    0 < B ∧ B < A ∧ 0 < F ∧
      ∃ κ : ℝ, ∀ t ∈ Set.Ioo a f,
        lastWordEvenRatio W s a f t = κ - B / (t - s) + A / (t - a) + F / (f - t) := by
  let B := W.eval s / ((a - s) * (f - s))
  let A := W.eval a / ((a - s) * (f - a))
  let F := W.eval f / ((f - s) * (f - a))
  let P := lastWordEvenUpperCubic s a f
  let v : Fin 3 → ℝ := ![s, a, f]
  have hsf := hsa.trans haf
  have hBs : 0 < (a - s) * (f - s) := mul_pos (sub_pos.mpr hsa) (sub_pos.mpr hsf)
  have hAs : 0 < (a - s) * (f - a) := mul_pos (sub_pos.mpr hsa) (sub_pos.mpr haf)
  have hB : 0 < B := div_pos hWs hBs
  have hA : B < A := by
    have h := div_lt_div_of_pos_left hWs hAs
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hsa f) (sub_pos.mpr hsa))
    exact h.trans_le (div_le_div_of_nonneg_right hWa hAs.le)
  have hF : 0 < F := div_pos hWf (mul_pos (sub_pos.mpr hsf) (sub_pos.mpr haf))
  have hv : Function.Injective v := by
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hsa
    · exact haf
  have hP : P = C (-1 : ℝ) * nodeProduct v := by
    unfold P lastWordEvenUpperCubic
    rw [nodeProduct, Fin.prod_univ_three]
    change _ = C (-1 : ℝ) * ((X - C s) * (X - C a) * (X - C f))
    rw [map_neg, C_1]
    ring
  have hLC : P.leadingCoeff = -1 := by
    rw [hP, leadingCoeff_mul, leadingCoeff_C, (nodeProduct_monic _).leadingCoeff, mul_one]
  have hP' : P = C P.leadingCoeff * nodeProduct v := by rw [hLC]; exact hP
  have hne : P ≠ 0 := leadingCoeff_ne_zero.mp (hLC.trans_ne (by norm_num))
  obtain ⟨Q, hQ, hid⟩ :=
    partialFraction_polynomial_of_degree (k := 0) hne hv hP' (by simpa using hd)
  have hQ' := eq_C_of_natDegree_le_zero hQ
  have hPs : P.derivative.eval s = -((a - s) * (f - s)) := by
    unfold P lastWordEvenUpperCubic
    simp [derivative_mul, derivative_sub]
    ring
  have hPa : P.derivative.eval a = (a - s) * (f - a) := by
    unfold P lastWordEvenUpperCubic
    simp [derivative_mul, derivative_sub]
  have hPf : P.derivative.eval f = -((f - s) * (f - a)) := by
    unfold P lastWordEvenUpperCubic
    simp [derivative_mul, derivative_sub]
  have hR₀ : residue P W v 0 = -B := by
    change W.eval s / P.derivative.eval s = _
    rw [hPs, div_neg]
  have hR₁ : residue P W v 1 = A := by
    change W.eval a / P.derivative.eval a = _
    rw [hPa]
  have hR₂ : residue P W v 2 = -F := by
    change W.eval f / P.derivative.eval f = _
    rw [hPf, div_neg]
  refine ⟨hB, hA, hF, Q.coeff 0, ?_⟩
  intro t ht
  have hts := hsa.trans ht.1
  have hPt : P.eval t ≠ 0 := by
    simp only [P, lastWordEvenUpperCubic, eval_sub, eval_mul, eval_X, eval_C]
    exact (mul_pos (mul_pos (sub_pos.mpr hts) (sub_pos.mpr ht.1)) (sub_pos.mpr ht.2)).ne'
  have he := partialFraction_eval hP' hid hPt
  rw [hQ', eval_C, Fin.sum_univ_three, hR₀, hR₁, hR₂] at he
  change W.eval t / P.eval t = Q.coeff 0 + (-B / (t - s) + A / (t - a) + -F / (t - f)) at he
  have hf : -F / (t - f) = F / (f - t) := by
    rw [show t - f = -(f - t) by ring, neg_div_neg_eq]
  rw [hf] at he
  change lastWordEvenRatio W s a f t = Q.coeff 0 - B / (t - s) + A / (t - a) + F / (f - t)
  unfold lastWordEvenRatio
  simp only [P, lastWordEvenUpperCubic, eval_sub, eval_mul, eval_X, eval_C] at he
  rw [he, neg_div]
  ring

end SPR.N7
