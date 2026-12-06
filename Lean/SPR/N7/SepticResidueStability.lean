import SPR.General.Interlacing
import SPR.General.RadiusBound.Axes

/-!
# Septic stability from a cubic even factor and positive residues

At order seven the odd block has the same degree as the even
block. Its nonnegative constant quotient adds a nonnegative
real part to the same right-half-plane resonator calculation.
-/

namespace SPR.N7

open Polynomial Complex SPR.General

set_option maxHeartbeats 1000000 in
-- Clearing the complex interpolation identity expands several finite products.
/-- Positive real residues at distinct positive even-root parameters suffice
for strict Hurwitz stability of the even/odd assembly. -/
theorem septic_hurwitz_of_positive_residues (e : Fin 3 → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ i, 0 < e i) (hinj : Function.Injective e) (O : ℝ[X])
    (hO : O.degree < 3)
    (hres : ∀ i, 0 < O.eval (-e i) / ∏ j ∈ Finset.univ.erase i, (e j - e i)) :
    IsHurwitz ((1 + C c * X) * (∏ i, (X + C (e i))).comp (X ^ 2) +
      X * O.comp (X ^ 2)) := by
  classical
  let v := fun i ↦ -e i
  let r := fun i ↦ O.eval (-e i) / ∏ j ∈ Finset.univ.erase i, (e j - e i)
  have hv : Set.InjOn v (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
    intro i _ j _ hij
    exact hinj (neg_inj.mp hij)
  have hinterp : O = ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (X + C (e j)) := by
    calc
      O = Lagrange.interpolate Finset.univ v (fun i ↦ O.eval (v i)) :=
        Lagrange.eq_interpolate hv (by simpa using hO)
      _ = _ := by
        rw [Lagrange.interpolate_eq_sum]
        simp [v, r, sub_eq_add_neg, add_comm]
  intro s hs
  by_contra! hRe
  have hz :
      (1 + (c : ℂ) * s) * (∏ i, (s ^ 2 + (e i : ℂ))) + s * O.eval₂ (algebraMap ℝ ℂ) (s ^ 2) = 0 := by
    simpa [IsRoot, eval_map, eval₂_comp, eval₂_finsetProd] using hs
  by_cases h : ∃ i, s ^ 2 + (e i : ℂ) = 0
  · obtain ⟨i, hi⟩ := h
    have hs2 : s ^ 2 = (-e i : ℝ) := by
      rw [ofReal_neg]
      exact eq_neg_of_add_eq_zero_left hi
    have hsne : s ≠ 0 := by
      intro hzero
      simp [hzero, (he i).ne'] at hi
    have hprod : (∏ j, (s ^ 2 + (e j : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hh := (mul_eq_zero.mp (by simpa [hprod] using hz :
      s * O.eval₂ (algebraMap ℝ ℂ) (s ^ 2) = 0)).resolve_left hsne
    rw [hs2] at hh
    change O.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (-e i)) = 0 at hh
    rw [eval₂_at_apply] at hh
    have hOr : O.eval (-e i) = 0 := by
      rw [Complex.coe_algebraMap] at hh
      exact_mod_cast hh
    simpa [hOr] using hres i
  · push Not at h
    let f : Fin 3 → ℂ := fun i ↦ s ^ 2 + (e i : ℂ)
    let P := ∏ i, f i
    have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ h i)
    have hrel (i : Fin 3) :
        (∏ j ∈ Finset.univ.erase i, (s ^ 2 + (e j : ℂ))) =
          P / (s ^ 2 + (e i : ℂ)) := by
      apply (eq_div_iff (h i)).2
      rw [mul_comm]
      exact Finset.mul_prod_erase _ f (Finset.mem_univ i)
    have heval : O.eval₂ (algebraMap ℝ ℂ) (s ^ 2) =
        ∑ i, (r i : ℂ) * (P / (s ^ 2 + (e i : ℂ))) := by
      conv_lhs => rw [hinterp]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_add, eval₂_X,
        Complex.coe_algebraMap, hrel]
    have hsum :
        (1 + (c : ℂ) * s) + ∑ i, (r i : ℂ) * (s / (s ^ 2 + (e i : ℂ))) = 0 := by
      rw [heval] at hz
      change (1 + (c : ℂ) * s) * P + _ = 0 at hz
      have hz' : ((1 + (c : ℂ) * s) * P +
          s * ∑ i, (r i : ℂ) * (P / (s ^ 2 + (e i : ℂ)))) / P = 0 := by
        rw [hz, zero_div]
      rw [add_div, mul_div_cancel_right₀ _ hp, Finset.mul_sum, Finset.sum_div] at hz'
      convert hz' using 2
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hp, h i]
    have hnonneg : ∀ i : Fin 3, 0 ≤ (r i : ℝ) * (s / (s ^ 2 + (e i : ℂ))).re :=
      fun i ↦ mul_nonneg (hres i).le (DegreeNecessity.resonator_nonneg hRe (he i).le)
    have hreal := congrArg Complex.re hsum
    simp only [add_re, one_re, re_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      zero_re] at hreal
    have hsum_nonneg : 0 ≤ ∑ i, r i * (s / (s ^ 2 + (e i : ℂ))).re :=
      Finset.sum_nonneg fun i _ ↦ hnonneg i
    linarith only [hreal, hsum_nonneg, mul_nonneg hc hRe]

end SPR.N7

/-!
# The alternating cubic factors

The last odd root contributes a positive factor at every even
pole. The remaining two odd roots use the checked interlacing
residues for a proper rational part.
-/

namespace SPR.N7

open Polynomial Complex SPR.General SPR.General.RadiusBound

/-- Three alternating even and odd positive root coordinates
with an even root first give a strictly Hurwitz septic assembly. -/
theorem septic_stable_of_interlacing (e o : Fin 3 → ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (he : ∀ i, 0 < e i) (hme : StrictMono e)
    (hio : ∀ i : Fin 2, e i.castSucc < o i.castSucc ∧ o i.castSucc < e i.succ)
    (hlast : e (Fin.last 2) < o (Fin.last 2)) :
    IsHurwitz (assemble (C A * ∏ i, (C (e i) - X)) (C B * ∏ i, (C (o i) - X))) := by
  classical
  let P : ℝ[X] := ∏ i, (X + C (e i))
  let Q : ℝ[X] := ∏ i, (X + C (o i))
  let c := B / A
  let R := C c * Q - C c * P
  have hc : 0 < c := div_pos hB hA
  have hmono (f : Fin 3 → ℝ) : (∏ i, (X + C (f i))).Monic :=
    monic_prod_of_monic _ _ (fun i _ ↦ by simpa only [map_neg, sub_neg_eq_add] using monic_X_sub_C (-(f i)))
  have hdeg (f : Fin 3 → ℝ) : (∏ i, (X + C (f i)) : ℝ[X]).natDegree = 3 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ by
      simpa only [map_neg, sub_neg_eq_add] using monic_X_sub_C (-(f i)))]
    simp [natDegree_X_add_C]
  have hRdeg : R.degree < 3 := by
    unfold R
    have hp : (C c * Q).natDegree = 3 := by
      rw [natDegree_C_mul hc.ne', hdeg]
    have hq : (C c * P).natDegree = 3 := by
      rw [natDegree_C_mul hc.ne', hdeg]
    have hp₀ : C c * Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc.ne') (hmono o).ne_zero
    have hq₀ : C c * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc.ne') (hmono e).ne_zero
    have h₀ : (C c * Q).degree = 3 := by
      rw [degree_eq_natDegree hp₀, hp]
      rfl
    have h₁ : (C c * P).degree = 3 := by
      rw [degree_eq_natDegree hq₀, hq]
      rfl
    have hlead : (C c * Q).leadingCoeff = (C c * P).leadingCoeff := by
      have hQl : Q.leadingCoeff = 1 := (hmono o).leadingCoeff
      have hPl : P.leadingCoeff = 1 := (hmono e).leadingCoeff
      simp only [leadingCoeff_mul, leadingCoeff_C, hQl, hPl]
    exact (degree_sub_lt (h₀.trans h₁.symm) hp₀ hlead).trans_le (le_of_eq h₀)
  have hR (i : Fin 3) : 0 < R.eval (-e i) / ∏ j ∈ Finset.univ.erase i, (e j - e i) := by
    have hz : P.eval (-e i) = 0 := by
      unfold P
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    unfold R
    rw [eval_sub, eval_mul, eval_mul, hz, mul_zero, sub_zero]
    have ho' : 0 < o (Fin.last 2) - e i := sub_pos.mpr
      ((hme.monotone (Fin.le_last i)).trans_lt hlast)
    have h := positive_residues_of_interlacing e (fun j : Fin 2 ↦ o j.castSucc) hme hio hc i
    rw [eval_mul, eval_C, eval_prod] at h
    unfold Q
    rw [eval_C, eval_prod, Fin.prod_univ_castSucc]
    have hlast' : (X + C (o (Fin.last 2))).eval (-e i) = o (Fin.last 2) - e i := by simp; ring
    rw [hlast']
    have heq : c * ((∏ j : Fin 2, (X + C (o j.castSucc)).eval (-e i)) *
          (o (Fin.last 2) - e i)) / (∏ j ∈ Finset.univ.erase i, (e j - e i)) =
        (o (Fin.last 2) - e i) *
          (c * (∏ j : Fin 2, (X + C (o j.castSucc)).eval (-e i)) /
            (∏ j ∈ Finset.univ.erase i, (e j - e i))) := by ring
    rw [heq]
    exact mul_pos ho' h
  have hp := septic_hurwitz_of_positive_residues e hc.le he hme.injective R hRdeg hR
  have hfactor : ∀ f : Fin 3 → ℝ, (∏ i, (C (f i) - X) : ℝ[X]).comp (-X) =
      ∏ i, (X + C (f i)) := by
    intro f
    rw [Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    simp [sub_eq_add_neg, add_comm]
  have hsplit : assemble (C A * ∏ i, (C (e i) - X)) (C B * ∏ i, (C (o i) - X)) =
      C A * ((1 + C c * X) * P.comp (X ^ 2) + X * R.comp (X ^ 2)) := by
    unfold assemble
    rw [mul_comp, mul_comp, C_comp, C_comp, hfactor e, hfactor o]
    change expand ℝ 2 (C A * P) + X * expand ℝ 2 (C B * Q) = _
    simp only [expand_eq_comp_X_pow, mul_comp, C_comp, R, sub_comp]
    have hAc : C A * C c = C B := by rw [← map_mul, show A * c = B by unfold c; field_simp [hA.ne']]
    linear_combination -(Q.comp (X ^ 2) * X) * hAc
  rw [hsplit]
  intro z hz
  have hm := hp z
  have hh := hz
  simp only [IsRoot, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hh
  have hA' : (algebraMap ℝ ℂ) A ≠ 0 := by
    rw [Complex.coe_algebraMap]
    exact_mod_cast hA.ne'
  exact hm ((mul_eq_zero.mp hh).resolve_left hA')

end SPR.N7
