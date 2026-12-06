import SPR.N7.SourceEventSigns

/-!
# The diagonal comparison degree budgets at a degenerate endpoint

The sixth-degree coefficient of either diagonal equals minus the
ordinary width of coefficient six. The diagonals are nonzero even when
that width vanishes, witnessed at an actual root of the odd midpoint.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound EventSign

noncomputable section

private theorem midpoint_axes_degree_le (K : Box 7) :
    (evenCenter K).natDegree ≤ 3 ∧ (oddCenter K).natDegree ≤ 3 := by
  rw [← (axes_midpoint K).1, ← (axes_midpoint K).2]
  exact ⟨evenAxis_degree_le (midpoint_mem K).2.1.le, oddAxis_degree_le (midpoint_mem K).2.1.le⟩

/-- Both diagonal comparisons have degree at most six. -/
theorem widthComparison_degree_le (K : Box 7) (add : Bool) :
    (widthComparison K add).natDegree ≤ 6 := by
  have he : (evenWidth K).natDegree ≤ 3 := by unfold evenWidth; compute_degree!
  have ho : (oddWidth K).natDegree ≤ 2 := by unfold oddWidth; compute_degree!
  have h := midpoint_axes_degree_le K
  unfold widthComparison
  rw [mul_assoc]
  exact natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (Nat.add_le_add he h.2))
    ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans ((Nat.add_le_add ho h.1).trans (by decide))))

/-- The coefficient at the budget limit is independent of the choice of
diagonal. A vanishing ordinary width leaves a degree available. -/
theorem widthComparison_coeff_six (K : Box 7) (add : Bool) :
    (widthComparison K add).coeff 6 = -width K 6 := by
  have he : (evenWidth K).natDegree ≤ 3 := by unfold evenWidth; compute_degree!
  have ho : (oddWidth K).natDegree ≤ 2 := by unfold oddWidth; compute_degree!
  have h := midpoint_axes_degree_le K
  have hsmall : ((oddWidth K) * evenCenter K).natDegree < 6 :=
    natDegree_mul_le.trans_lt ((Nat.add_le_add ho h.1).trans_lt (by decide))
  have hE : (evenWidth K).coeff 3 = width K 6 := by
    norm_num [evenWidth, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  have hO : (oddCenter K).coeff 3 = -1 := by
    have ha := midpoint_mem K
    have h₇ : (monicPoly K.midpoint).coeff 7 = 1 := by
      exact (congrArg (monicPoly K.midpoint).coeff ha.2.1.symm).trans ha.1.leadingCoeff
    rw [← (axes_midpoint K).2, coeff_oddAxis]
    norm_num [h₇]
  unfold widthComparison
  rw [mul_assoc, coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hsmall, mul_zero, add_zero]
  calc
    ((evenWidth K) * oddCenter K).coeff 6 = (evenWidth K).coeff 3 * (oddCenter K).coeff 3 :=
      coeff_mul_add_eq_of_natDegree_le he h.2
    _ = -width K 6 := by rw [hE, hO, mul_neg_one]

/-- A diagonal taking the value of the nonzero product of the odd
width and the even midpoint at an odd midpoint root is nonzero. -/
theorem widthComparison_ne_zero {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) (add : Bool) :
    widthComparison K add ≠ 0 := by
  let x := sourceRootEvents K hs 4
  have hx : 0 < x := sourceRootEvents_pos hs 4
  have ho : (oddCenter K).eval x = 0 := sourceRootEvents_channel_zero hs 4
  have hsign : ofReal ((evenCenter K).eval x) = .neg := by
    have h := sourceAxis_sign_at_root hs hf 4 1
    exact h
  have he : (evenCenter K).eval x ≠ 0 := (ofReal_eq_neg.mp hsign).ne
  have hw := (parity_widths_pos hs hf hx).2.ne'
  intro hz
  have h := congrArg (eval x) hz
  simp only [widthComparison, eval_add, eval_mul, eval_C, eval_zero, ho, mul_zero, zero_add] at h
  exact (mul_ne_zero (mul_ne_zero (by split <;> norm_num) hw) he) h

end

end SPR.N7
