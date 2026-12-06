import SPR.N7.DirectEvenReplacement

/-!
# Strict drop of the secondary ordinary width score

The direct even-width change leaves the high-priority odd
coordinate fixed and turns one of two positive ordinary even
coordinates to zero.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- Removing the constant or quadratic even width gives a
strictly smaller score when both were positive originally. -/
theorem replaceEvenWidth_widthScore_lt (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (h₀ : 0 < width K 0) (h₄ : 0 < width K 4) (hface : W.coeff 0 = 0 ∨ W.coeff 2 = 0) :
    widthScore (replaceEvenWidth K W hW) < widthScore K := by
  let J := replaceEvenWidth K W hW
  have h₃ := replaceEvenWidth_odd_bounds K W hW (3 : Fin 7) (by decide)
  have h0 : width J 0 = W.coeff 0 := replaceEvenWidth_width K W hW 0 (by decide)
  have h4 : width J 4 = W.coeff 2 := replaceEvenWidth_width K W hW 4 (by decide)
  have hL₀ : K.lower 0 < K.upper 0 := sub_pos.mp h₀
  have hL₄ : K.lower 4 < K.upper 4 := sub_pos.mp h₄
  change widthScore J < widthScore K
  unfold widthScore
  change J.lower 3 = K.lower 3 ∧ J.upper 3 = K.upper 3 at h₃
  rw [h₃.1, h₃.2, if_pos hL₀, if_pos hL₄]
  rcases hface with h | h
  · have he : J.upper 0 = J.lower 0 := sub_eq_zero.mp (h0.trans h)
    have hdrop : ¬ J.lower 0 < J.upper 0 := by rw [he]; exact lt_irrefl _
    rw [if_neg hdrop]
    split_ifs <;> omega
  · have he : J.upper 4 = J.lower 4 := sub_eq_zero.mp (h4.trans h)
    have hdrop : ¬ J.lower 4 < J.upper 4 := by rw [he]; exact lt_irrefl _
    rw [if_neg hdrop]
    split_ifs <;> omega

end SPR.N7
