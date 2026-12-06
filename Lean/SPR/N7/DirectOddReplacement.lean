import SPR.N7.DirectEvenReplacement

/-!
# Replacing the ordinary odd width at a fixed lower axis

The even intervals and the lower odd axis remain the original
ones. The new upper odd axis is obtained by adding the
prescribed ordinary quadratic width.
-/

namespace SPR.N7

open Polynomial SPR.General
open SPR.General.RadiusBound (evenAxis oddAxis coeff_evenAxis coeff_oddAxis)

noncomputable section

/-- The new original-coordinate box with fixed even intervals
and lower odd axis, and a prescribed ordinary odd width. -/
def replaceOddWidth (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i) : Box 7 where
  lower j := if (j : ℕ) % 2 ≠ 0 ∧ (j : ℕ) / 2 % 2 ≠ 0
    then K.upper j - W.coeff ((j : ℕ) / 2) else K.lower j
  upper j := if (j : ℕ) % 2 ≠ 0 ∧ (j : ℕ) / 2 % 2 = 0
    then K.lower j + W.coeff ((j : ℕ) / 2) else K.upper j
  ordered j := by
    split_ifs with h₀ h₁ h₁
    · exact (h₀.2 h₁.2).elim
    · exact sub_le_self _ (hW _)
    · exact le_add_of_nonneg_right (hW _)
    · exact K.ordered j

/-- Each original even interval is fixed. -/
theorem replaceOddWidth_even_bounds (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (j : Fin 7) (hj : (j : ℕ) % 2 = 0) :
    (replaceOddWidth K W hW).lower j = K.lower j ∧
      (replaceOddWidth K W hW).upper j = K.upper j := by
  simp [replaceOddWidth, hj]

/-- Each new odd interval has the corresponding ordinary
coefficient of the prescribed width. -/
theorem replaceOddWidth_width (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (j : Fin 7) (hj : (j : ℕ) % 2 ≠ 0) :
    width (replaceOddWidth K W hW) j = W.coeff ((j : ℕ) / 2) := by
  have hmod : (j : ℕ) / 2 % 2 = 0 ∨ (j : ℕ) / 2 % 2 = 1 := by omega
  have hj' : (j : ℕ) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [width, replaceOddWidth, hj, hj', h]

/-- The ordinary odd width of the new box is the exact chosen
quadratic, with all zero coordinates allowed. -/
theorem replaceOddWidth_oddWidth (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (hdeg : W.natDegree ≤ 2) : oddWidth (replaceOddWidth K W hW) = W := by
  have h₀ : width (replaceOddWidth K W hW) 1 = W.coeff 0 :=
    replaceOddWidth_width K W hW 1 (by decide)
  have h₁ : width (replaceOddWidth K W hW) 3 = W.coeff 1 :=
    replaceOddWidth_width K W hW 3 (by decide)
  have h₂ : width (replaceOddWidth K W hW) 5 = W.coeff 2 :=
    replaceOddWidth_width K W hW 5 (by decide)
  conv_rhs => rw [W.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
  simp [oddWidth, h₀, h₁, h₂, Finset.sum_range_succ]

/-- Both original even axes remain fixed. -/
theorem replaceOddWidth_evenEnd (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i) (e : Bool) :
    evenEnd (replaceOddWidth K W hW) e = evenEnd K e := by
  let J := replaceOddWidth K W hW
  ext i
  simp only [evenEnd, coeff_evenAxis]
  congr 1

/-- The original lower odd axis remains fixed. -/
theorem replaceOddWidth_lower_oddEnd (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i) :
    oddEnd (replaceOddWidth K W hW) false = oddEnd K false := by
  let J := replaceOddWidth K W hW
  ext i
  simp only [oddEnd, coeff_oddAxis]
  congr 1

/-- The new upper odd reading adds the prescribed whole width
to the same lower endpoint. -/
theorem replaceOddWidth_upper_reading (K : Box 7) (W : ℝ[X])
    (hW : ∀ i, 0 ≤ W.coeff i) (hdeg : W.natDegree ≤ 2) (t : ℝ) :
    (oddEnd (replaceOddWidth K W hW) true).eval t = (oddEnd K false).eval t + W.eval t := by
  have he := eval_oddEnd_sub_oddEnd (replaceOddWidth K W hW) t
  rw [replaceOddWidth_lower_oddEnd, replaceOddWidth_oddWidth K W hW hdeg] at he
  linarith only [he]

/-- Removing the original positive odd linear width strictly
improves the first coordinate of the width criterion. -/
theorem replaceOddWidth_widthScore_lt (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (hold : 0 < width K 3) (hnew : W.coeff 1 = 0) :
    widthScore (replaceOddWidth K W hW) < widthScore K := by
  let J := replaceOddWidth K W hW
  have hW₃ : width J 3 = W.coeff 1 := replaceOddWidth_width K W hW 3 (by decide)
  have hz : J.upper 3 = J.lower 3 := sub_eq_zero.mp (hW₃.trans hnew)
  have hn : ¬ J.lower 3 < J.upper 3 := by rw [hz]; exact lt_irrefl _
  have hp : K.lower 3 < K.upper 3 := sub_pos.mp hold
  change widthScore J < widthScore K
  unfold widthScore
  rw [if_neg hn, if_pos hp]
  split_ifs <;> omega

end

end SPR.N7
