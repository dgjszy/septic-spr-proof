import SPR.General.FiniteContactMoment
import SPR.N7.LastWordLateMovingPoint

/-!
# A five-sign test for the actual lower even window

The two ordinary even endpoints differ by the same width at both
late readings. A degree-three interpolation sum on five distinct
physical positions gives a strict comparison of their width prices.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The full ordinary even width divided by the same three actual upper contacts. -/
noncomputable def lastWordEvenRatio (W : ℝ[X]) (s a f t : ℝ) : ℝ :=
  W.eval t / ((t - s) * (t - a) * (f - t))

/-- The five actual sign readings force the strict late width comparison. -/
theorem lastWord_even_ratio_lt {Fplus Fminus W : ℝ[X]} {s a t e f : ℝ}
    (hsa : s < a) (hat : a < t) (hte : t < e) (hef : e < f)
    (hdeg : Fplus.natDegree ≤ 3) (hW : W = Fplus - Fminus)
    (hs : 0 < Fplus.eval s) (ha : Fplus.eval a ≤ 0)
    (ht : 0 ≤ Fminus.eval t) (he : Fminus.eval e < 0) (hf : 0 < Fplus.eval f) :
    lastWordEvenRatio W s a f t < lastWordEvenRatio W s a f e := by
  let v : Fin 5 → ℝ := ![s, a, t, e, f]
  let δ := nodeDenominator v
  have hva : StrictMono v := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hsa
    · exact hat
    · exact hte
    · exact hef
  have hδ₀ : 0 < δ 0 := by
    have h := signed_nodeDenominator_pos hva 0
    norm_num at h
    exact h
  have hδ₁ : δ 1 < 0 := by
    dsimp only [δ]
    have h := signed_nodeDenominator_pos hva 1
    norm_num at h
    linarith only [h]
  have hδ₂ : 0 < δ 2 := by
    have h := signed_nodeDenominator_pos hva 2
    norm_num at h
    exact h
  have hδ₃ : δ 3 < 0 := by
    dsimp only [δ]
    have h := signed_nodeDenominator_pos hva 3
    norm_num at h
    linarith only [h]
  have hδ₄ : 0 < δ 4 := by
    have h := signed_nodeDenominator_pos hva 4
    norm_num at h
    exact h
  have h0 := div_pos hs hδ₀
  have h1 := div_nonneg_of_nonpos ha hδ₁.le
  have h2 := div_nonneg ht hδ₂.le
  have h3 := div_pos_of_neg_of_neg he hδ₃
  have h4 := div_pos hf hδ₄
  have hsum : ∑ i, Fplus.eval (v i) / δ i = 0 := by
    exact sum_eval_div_nodeDenominator (k := 3) hva.injective hdeg
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three] at hsum
  change Fplus.eval s / δ 0 + (Fplus.eval a / δ 1 + (Fplus.eval t / δ 2 +
    Fplus.eval e / δ 3 + Fplus.eval f / δ 4)) = 0 at hsum
  have hDt : Fminus.eval t / δ 2 = Fplus.eval t / δ 2 - W.eval t / δ 2 := by
    rw [hW, eval_sub, sub_div]
    ring
  have hDe : Fminus.eval e / δ 3 = Fplus.eval e / δ 3 - W.eval e / δ 3 := by
    rw [hW, eval_sub, sub_div]
    ring
  have hh : W.eval t / δ 2 + W.eval e / δ 3 < 0 := by
    rw [hDt] at h2
    rw [hDe] at h3
    linarith only [h0, h1, h2, h3, h4, hsum]
  have htδ : δ 2 = (t - s) * (t - a) * (f - t) * (e - t) := by
    unfold δ nodeDenominator
    rw [show Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} by decide +kernel]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, not_false_eq_true, or_self]
    change (t - s) * ((t - a) * ((t - e) * (t - f))) = _
    ring
  have heδ : δ 3 = -((e - s) * (e - a) * (f - e) * (e - t)) := by
    unfold δ nodeDenominator
    rw [show Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} by decide +kernel]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, not_false_eq_true, or_self]
    change (e - s) * ((e - a) * ((e - t) * (e - f))) = _
    ring
  have htread : W.eval t / δ 2 = lastWordEvenRatio W s a f t / (e - t) := by
    rw [htδ, lastWordEvenRatio, div_div]
  have heread : W.eval e / δ 3 = -(lastWordEvenRatio W s a f e / (e - t)) := by
    rw [heδ, lastWordEvenRatio, div_neg, div_div]
  rw [htread, heread, ← sub_eq_add_neg, ← sub_div] at hh
  have hh' := (div_lt_iff₀ (sub_pos.mpr hte)).mp hh
  rw [zero_mul] at hh'
  change lastWordEvenRatio W s a f t - lastWordEvenRatio W s a f e < 0 at hh'
  exact sub_neg.mp hh'

end SPR.N7
