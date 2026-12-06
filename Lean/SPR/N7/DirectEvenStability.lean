import SPR.N7.DirectEvenReplacement
import SPR.N7.DirectCubicAlternation
import SPR.N7.SepticResidueStability
import Mathlib.Analysis.Polynomial.Basic

/-!
# Stability of the whole box from the fixed extreme odd roots

The even axis of every member has a root in each required
gap for both fixed odd endpoints. Each odd member then has
the alternating signs at those same even roots. The verified
septic interlacing criterion closes the full ordinary box.
-/

namespace SPR.N7

open Polynomial Set Filter SPR.General
open SPR.General.RadiusBound (assemble assemble_axes evenAxis oddAxis coeff_oddAxis
  evenAxis_degree_le oddAxis_degree_le)

/-- The exact real zero set of a nonzero constant times three linear factors. -/
theorem range_direct_cubic {P : ℝ[X]} {c : ℝ} {r : Fin 3 → ℝ}
    (hc : c ≠ 0) (hP : P = C c * ∏ i, (C (r i) - X)) :
    Set.range r = {t | P.eval t = 0} := by
  ext t
  rw [Set.mem_setOf_eq]
  conv_rhs => rw [hP]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    mul_eq_zero, hc, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero,
    Set.mem_range]

/-- Strict even signs at both actual odd endpoint triples suffice
for all members of the ordinary closed septic box. -/
theorem stable_of_even_signs_at_odd_ends (K : Box 7) (q : Bool → Fin 3 → ℝ)
    (A : Bool → ℝ) (hA : ∀ o, 0 < A o)
    (hq₀ : ∀ o, 0 < q o 0) (hq : ∀ o, StrictMono (q o))
    (hodd : ∀ o, oddEnd K o = C (A o) * ∏ i, (C (q o i) - X))
    (hconstant : 0 < (evenEnd K false).eval 0)
    (hsign : ∀ e o, (evenEnd K e).eval (q o 0) < 0 ∧
      0 < (evenEnd K e).eval (q o 1) ∧ (evenEnd K e).eval (q o 2) < 0) :
    K.Stable := by
  intro a ha
  let F := evenAxis a
  let S := oddAxis a
  have hFd : F.natDegree ≤ 3 := evenAxis_degree_le ha.2.1.le
  have hSd : S.natDegree ≤ 3 := oddAxis_degree_le ha.2.1.le
  have hF₀ : 0 < F.eval 0 :=
    hconstant.trans_le (parityEnd_bounds ha (le_refl (0 : ℝ))).1
  have hq₁ (j : Bool) : q j 0 < q j 1 := hq j (by decide)
  have hq₂ (j : Bool) : q j 1 < q j 2 := hq j (by decide)
  have hqLast (j : Bool) : 0 < q j 2 := (hq₀ j).trans ((hq₁ j).trans (hq₂ j))
  have heRoots (o : Bool) :
      ∃ r : Fin 3 → ℝ, StrictMono r ∧ r 0 ∈ Ioo 0 (q o 0) ∧
        r 1 ∈ Ioo (q o 0) (q o 1) ∧ r 2 ∈ Ioo (q o 1) (q o 2) ∧
        0 < -F.coeff 3 ∧ F = C (-F.coeff 3) * ∏ i, (C (r i) - X) := by
    have h1 := (parityEnd_bounds ha (hq₀ o).le).2.1
    have h2 := (parityEnd_bounds ha ((hq₀ o).trans (hq₁ o)).le).1
    have h3 := (parityEnd_bounds ha (hqLast o).le).2.1
    exact direct_cubic_roots_from_signs hFd (hq₀ o) (hq₁ o) (hq₂ o) hF₀
      (h1.trans_lt (hsign true o).1) ((hsign false o).2.1.trans_le h2)
      (h3.trans_lt (hsign true o).2.2)
  choose r hr hr₀ hr₁ hr₂ hc hF using heRoots
  let e := r false
  have he (o : Bool) : r o = e := by
    apply ((hr o).range_inj (hr false)).mp
    rw [range_direct_cubic (hc o).ne' (hF o), range_direct_cubic (hc false).ne' (hF false)]
  have h0 (o : Bool) : e 0 ∈ Ioo 0 (q o 0) := he o ▸ hr₀ o
  have h1 (o : Bool) : e 1 ∈ Ioo (q o 0) (q o 1) := he o ▸ hr₁ o
  have h2 (o : Bool) : e 2 ∈ Ioo (q o 1) (q o 2) := he o ▸ hr₂ o
  have heo : StrictMono e := hr false
  have hepos (i : Fin 3) : 0 < e i :=
    (h0 false).1.trans_le (heo.monotone (Fin.zero_le i))
  have hOdd (o : Bool) (t : ℝ) :
      (oddEnd K o).eval t = A o * ((q o 0 - t) * (q o 1 - t) * (q o 2 - t)) := by
    rw [hodd o]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, Fin.prod_univ_three]
  have hS₀ : 0 < S.eval (e 0) := by
    have hp₀ := sub_pos.mpr (h0 false).2
    have hp₁ := sub_pos.mpr ((h0 false).2.trans (hq₁ false))
    have hp₂ := sub_pos.mpr ((h0 false).2.trans ((hq₁ false).trans (hq₂ false)))
    have h := mul_pos (hA false) (mul_pos (mul_pos hp₀ hp₁) hp₂)
    rw [← hOdd false] at h
    exact h.trans_le (parityEnd_bounds ha (hepos 0).le).2.2.1
  have hS₁ : S.eval (e 1) < 0 := by
    have hn₀ := sub_neg.mpr (h1 true).1
    have hp₁ := sub_pos.mpr (h1 true).2
    have hp₂ := sub_pos.mpr ((h1 true).2.trans (hq₂ true))
    have h := mul_neg_of_pos_of_neg (hA true)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn₀ hp₁) hp₂)
    rw [← hOdd true] at h
    exact (parityEnd_bounds ha (hepos 1).le).2.2.2.trans_lt h
  have hS₂ : 0 < S.eval (e 2) := by
    have hn₀ := sub_neg.mpr ((hq₁ false).trans (h2 false).1)
    have hn₁ := sub_neg.mpr (h2 false).1
    have hp₂ := sub_pos.mpr (h2 false).2
    have h := mul_pos (hA false) (mul_pos (mul_pos_of_neg_of_neg hn₀ hn₁) hp₂)
    rw [← hOdd false] at h
    exact h.trans_le (parityEnd_bounds ha (hepos 2).le).2.2.1
  have hS₃ : S.coeff 3 = -1 := by
    have ha₇ : a.coeff 7 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    unfold S
    rw [coeff_oddAxis]
    norm_num [ha₇]
  have hSc : S.coeff 3 ≠ 0 := by rw [hS₃]; norm_num
  have hSd' : S.natDegree = 3 := hSd.antisymm (le_natDegree_of_ne_zero hSc)
  have hS' : S ≠ 0 := fun h ↦ hSc (by simp [h])
  have hlead : S.leadingCoeff = -1 := by rw [← coeff_natDegree, hSd', hS₃]
  have hdegree : 0 < S.degree := by rw [degree_eq_natDegree hS', hSd']; norm_num
  have htail := (S.tendsto_atBot_of_leadingCoeff_nonpos hdegree
    (hlead ▸ (by norm_num : (-1 : ℝ) ≤ 0))).eventually (eventually_lt_atBot (0 : ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp htail
  let w := max M (e 2) + 1
  have hwe : e 2 < w := (le_max_right M (e 2)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hw : S.eval w < 0 :=
    hM w ((le_max_left M (e 2)).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨o, _, ho₀, ho₁, ho₂, hb, ho⟩ := direct_cubic_roots_from_signs hSd
    (heo (by decide : (0 : Fin 3) < 1)) (heo (by decide : (1 : Fin 3) < 2)) hwe hS₀ hS₁ hS₂ hw
  have horder (i : Fin 2) : e i.castSucc < o i.castSucc ∧ o i.castSucc < e i.succ := by
    fin_cases i
    · exact ho₀
    · exact ho₁
  rw [← assemble_axes a]
  change IsHurwitz (assemble F S)
  rw [hF false, ho]
  exact septic_stable_of_interlacing e o (hc false) hb hepos heo horder ho₂.1

end SPR.N7
