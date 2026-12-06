import SPR.N7.SampledWalk
import SPR.N7.ComparisonReadout
import SPR.N7.ComparisonOrigin
import SPR.N7.ComparisonTail
import SPR.N7.DiagonalBudgets

/-!
# Endpoint conditions for all seven comparisons

The startup and tail sign tables are justified by the zero-frequency
values and the coefficients at the degree caps. If a prescribed
strict sign vanishes, the actual root or degree drop pays for one
synthetic read in the sampled walk.
-/

namespace SPR.N7

open Polynomial SPR.General EventSign Filter

noncomputable section

/-- The weak sign of an actual endpoint value or potential leading
coefficient. The zero entry gives no sign requirement. -/
def EventSign.WeaklyReads (s : EventSign) (x : ℝ) : Prop :=
  match s with
  | .neg => x ≤ 0
  | .zero => True
  | .pos => 0 ≤ x

private theorem reads_or_zero {s : EventSign} {x : ℝ} (h : s.WeaklyReads x) :
    s.Reads x ∨ x = 0 := by
  cases s with
  | neg =>
    change x ≤ 0 at h
    exact h.lt_or_eq.imp (fun hn ↦ Or.inr (ofReal_eq_neg.mpr hn)) id
  | zero => exact Or.inl (Or.inl rfl)
  | pos =>
    change 0 ≤ x at h
    exact h.lt_or_eq.imp (fun hp ↦ Or.inr (ofReal_eq_pos.mpr hp)) Eq.symm

private theorem eventual_tail_or_smaller {p : ℝ[X]} {cap : ℕ} {s : EventSign}
    (hc : 0 < cap) (hd : p.natDegree ≤ cap) (h : s.WeaklyReads (p.coeff cap)) :
    (∀ᶠ x : ℝ in atTop, s.Reads (p.eval x)) ∨ p.natDegree < cap := by
  by_cases hsmall : p.natDegree < cap
  · exact Or.inr hsmall
  have hdeg : p.natDegree = cap := hd.antisymm (le_of_not_gt hsmall)
  have hpos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (hdeg ▸ hc)
  have hl : p.leadingCoeff = p.coeff cap := by rw [← hdeg, coeff_natDegree]
  by_cases hz : p.coeff cap = 0
  · have hn : p = 0 := leadingCoeff_eq_zero.mp (hl.trans hz)
    simp [hn] at hdeg
    omega
  · left
    cases s with
    | neg =>
      change p.coeff cap ≤ 0 at h
      exact ((p.tendsto_atBot_of_leadingCoeff_nonpos hpos (hl.trans_le h)).eventually_lt_atBot 0).mono
        (fun _ hx ↦ Or.inr (ofReal_eq_neg.mpr hx))
    | zero => exact Eventually.of_forall fun _ ↦ Or.inl rfl
    | pos =>
      change 0 ≤ p.coeff cap at h
      exact ((p.tendsto_atTop_of_leadingCoeff_nonneg hpos (hl.symm ▸ h)).eventually_gt_atTop 0).mono
        (fun _ hx ↦ Or.inr (ofReal_eq_pos.mpr hx))

private theorem endpoint_of_weak_reads {p : ℝ[X]} {cap : ℕ} {s t : EventSign}
    (hc : 0 < cap) (hn : p ≠ 0) (hd : p.natDegree ≤ cap)
    (hz : s.WeaklyReads (p.eval 0)) (ht : t.WeaklyReads (p.coeff cap)) :
    ComparisonEndpointBudget p cap s t :=
  ⟨hn, hd, reads_or_zero hz, eventual_tail_or_smaller hc hd ht⟩

private theorem ne_zero_of_eval_at_zero_pos {p : ℝ[X]} (h : 0 < p.eval 0) : p ≠ 0 := by
  intro hp
  simp [hp] at h

private theorem ne_zero_of_coeff_lt_zero {p : ℝ[X]} {i : ℕ} (h : p.coeff i < 0) : p ≠ 0 := by
  intro hp
  simp [hp] at h

private theorem ne_zero_of_coeff_pos {p : ℝ[X]} {i : ℕ} (h : 0 < p.coeff i) : p ≠ 0 := by
  intro hp
  simp [hp] at h

private theorem widthComparison_plus_eval_zero_nonneg {K : Box 7} (hs : K.Stable) :
    0 ≤ (widthComparison K true).eval 0 := by
  have he : 0 ≤ (evenCenter K).eval 0 := by
    simp only [evenCenter, eval_C_mul, eval_add]
    exact mul_nonneg (by norm_num)
      (add_nonneg (evenEnd_at_zero_pos hs true).le (evenEnd_at_zero_pos hs false).le)
  have ho : 0 ≤ (oddCenter K).eval 0 := by
    simp only [oddCenter, eval_C_mul, eval_add]
    exact mul_nonneg (by norm_num)
      (add_nonneg (oddEnd_at_zero_pos hs true).le (oddEnd_at_zero_pos hs false).le)
  have hwE : 0 ≤ (evenWidth K).eval 0 := by
    simpa [evenWidth] using width_nonneg K 0
  have hwO : 0 ≤ (oddWidth K).eval 0 := by
    simpa [oddWidth] using width_nonneg K 1
  simpa [widthComparison] using add_nonneg (mul_nonneg hwE ho) (mul_nonneg hwO he)

/-- Each of the actual comparison polynomials supplies the endpoint
conditions of the finite count, including all three remaining types
and both possible endpoint cancellations. -/
theorem physicalComparison_endpoint_budget {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (i : Fin 7) :
    let b := numeratorPoly D.weak
    let k := physicalPhaseWordKind b
    ComparisonEndpointBudget (comparisonPolynomial K b i) (degreeCaps k i)
      (startSigns k i) (tailSigns k i) := by
  let b := numeratorPoly D.weak
  let k := physicalPhaseWordKind b
  have hdeg := comparison_degree_budgets K (natDegree_numeratorPoly_le D.weak)
  have htop7 (hd : b.natDegree = 7) := comparison_tail_of_degree_seven hs hf D hd
  have hdplus := widthComparison_plus_eval_zero_nonneg hs
  have hdtop (s : Bool) : (widthComparison K s).coeff 6 ≤ 0 :=
    (widthComparison_coeff_six K s).trans_le (neg_nonpos.mpr (width_nonneg K 6))
  have hdiags (origin : EventSign) (s : Bool)
      (h : origin.WeaklyReads ((widthComparison K s).eval 0)) :
      ComparisonEndpointBudget (widthComparison K s) 6 origin .neg :=
    endpoint_of_weak_reads (by decide) (widthComparison_ne_zero hs hf s)
      (widthComparison_degree_le K s) h (hdtop s)
  change ComparisonEndpointBudget _ (degreeCaps k i) (startSigns k i) (tailSigns k i)
  rcases weakReference_remaining_types hs hf D with ⟨h7, h₀, _⟩ |
      ⟨h6, h₀, _⟩ | ⟨h7, h₀, _⟩
  · have hb7 : (numeratorPoly D.weak).coeff 7 ≠ 0 := by
      have h := (congrArg b.coeff h7.symm).trans (coeff_natDegree (p := b))
      exact h.trans_ne (weakReference_properties hs D).2.2.1.ne'
    have hk : k = .interior := by simp [k, b, physicalPhaseWordKind, h₀, hb7]
    have ⟨hE, hO, hW⟩ := comparison_signs_at_zero_of_nonzero hs hf D h₀
    have ⟨hTE, hTO, hTW⟩ := htop7 h7
    have ⟨hDE, hDO, hDW⟩ := hdeg
    simp only [h₀, hb7, false_or, if_false] at hDE hDO hDW
    simp only [h₀, if_false] at hTE hTO hTW
    rw [hk]
    fin_cases i
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hE false))
        (hDE false) (hE false).le (hTE false).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hE true))
        (hDE true) (hE true).le (hTE true).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hO false))
        (hDO false) (hO false).le (hTO false).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hO true))
        (hDO true) (hO true).le (hTO true).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos hW) hDW hW.le hTW.le
    · exact hdiags .zero false trivial
    · exact hdiags .pos true hdplus
  · have hb7 : (numeratorPoly D.weak).coeff 7 = 0 :=
      coeff_eq_zero_of_natDegree_lt (h6 ▸ (by decide : 6 < 7))
    have hk : k = .infinity := by simp [k, b, physicalPhaseWordKind, h₀, hb7]
    have ⟨hE, hO, hW⟩ := comparison_signs_at_zero_of_nonzero hs hf D h₀
    have ⟨hTO, hTW⟩ := comparison_tail_of_degree_six hs hf D h6
    have ⟨hDE, hDO, hDW⟩ := hdeg
    simp only [hb7, or_true, if_true] at hDE hDO hDW
    rw [hk]
    fin_cases i
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hE false))
        (hDE false) (hE false).le trivial
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hE true))
        (hDE true) (hE true).le trivial
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hO false))
        (hDO false) (hO false).le (hTO false).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hO true))
        (hDO true) (hO true).le (hTO true).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos hW) hDW hW.le hTW
    · exact hdiags .zero false trivial
    · exact hdiags .pos true hdplus
  · have hk : k = .origin := by simp [k, b, physicalPhaseWordKind, h₀]
    have ⟨hE, hW⟩ := comparison_signs_at_zero_of_origin hs hf D h₀
    have ⟨hTE, hTO, hTW⟩ := htop7 h7
    have ⟨hDE, hDO, hDW⟩ := hdeg
    simp only [h₀, true_or, if_true] at hDE hDO hDW
    simp only [h₀, if_true] at hTE hTO hTW
    rw [hk]
    fin_cases i
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hE false))
        (hDE false) (hE false).le (hTE false).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_eval_at_zero_pos (hE true))
        (hDE true) (hE true).le (hTE true).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_coeff_lt_zero (hTO false))
        (hDO false) trivial (hTO false).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_coeff_lt_zero (hTO true))
        (hDO true) trivial (hTO true).le
    · exact endpoint_of_weak_reads (by decide) (ne_zero_of_coeff_pos hTW) hDW hW hTW.le
    · exact hdiags .zero false trivial
    · exact hdiags .pos true hdplus

end

end SPR.N7
