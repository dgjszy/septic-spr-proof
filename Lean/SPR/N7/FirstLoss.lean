import SPR.General.ContactRows

/-!
# The first-loss representative for the original seventh-order problem

Choose an ordinary failed box by the width criterion of the December 5
proof, then take its first failing midpoint contraction. The width
selection is performed over all original boxes, including degenerate ones.
-/

namespace SPR.N7

open SPR.General

noncomputable section

/-- The full seventh-order statement in the original ordinary box model. -/
abbrev RobustSPRStatement : Prop := P 7

/-- The priority score encodes the lexicographic width criterion (2).
The high-priority coordinate is the coefficient of `t` in the odd width.
The other two indicators are the constant and squared terms of the even width. -/
def widthScore (K : Box 7) : ℕ :=
  3 * (if K.lower 3 < K.upper 3 then 1 else 0) +
    (if K.lower 0 < K.upper 0 then 1 else 0) +
    (if K.lower 4 < K.upper 4 then 1 else 0)

theorem widthScore_contract (K : Box 7) {r : ℝ} (hr : 0 < r) :
    widthScore (K.contract r hr.le) = widthScore K := by
  have he (j : Fin 7) : (K.contract r hr.le).lower j < (K.contract r hr.le).upper j ↔
      K.lower j < K.upper j := by
    rw [← sub_pos, K.contract_width hr.le, mul_pos_iff_of_pos_left hr, sub_pos]
  simp only [widthScore,he]

/-- A failed seventh-order box gives an actual stable failed box of minimal
width score with a nonzero common weak vector and at most eight actual contacts.
The same first-loss box is used for all these conclusions. -/
theorem firstLoss_minimal_width (hf : ¬ RobustSPRStatement) :
    ∃ K : Box 7, K.Stable ∧ ¬ K.HasSPR ∧
      (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
      Nonempty K.ContactCertificate := by
  classical
  have hex : ∃ K : Box 7, K.Stable ∧ ¬ K.HasSPR := by
    by_contra! h
    exact hf (fun K hs ↦ h K hs)
  have hscore : ∃ m : ℕ, ∃ K : Box 7, K.Stable ∧ ¬ K.HasSPR ∧ widthScore K = m := by
    obtain ⟨K,hs,h⟩ := hex
    exact ⟨widthScore K,K,hs,h,rfl⟩
  obtain ⟨K,hs,hk,hmin⟩ := Nat.find_spec hscore
  obtain ⟨r,hr,hr₁,hfail,hcert⟩ := K.first_loss_has_contactCertificate hs hk
  refine ⟨K.contract r hr.le,K.contract_stable hs hr.le hr₁,hfail,?_,hcert⟩
  intro J hsJ hfJ
  rw [widthScore_contract K hr, hmin]
  exact Nat.find_min' hscore ⟨J,hsJ,hfJ,rfl⟩

end

end SPR.N7
