import SPR.General.RadiusBound.PartialFractions

/-!
# Real partial fractions and their derivatives

The affine part is separated from the original residues. Its two
coefficients are read from the original polynomial identity.
-/
namespace SPR.General.RadiusBound

open Polynomial Filter
noncomputable section

theorem eval_ne_of_node_factor {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0)
    {x : ℝ} (hx : ∀ j, x ≠ a j) : A.eval x ≠ 0 := by
  have he := congrArg (eval x) hA
  simp only [eval_mul, eval_C, eval_nodeProduct] at he
  rw [he]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hAn)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hx j))

theorem eval_at_node_eq_zero {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (i : Fin N) : A.eval (a i) = 0 := by
  conv_lhs => rw [hA, ← nodeOmit_factor a i]
  simp

theorem degree_of_node_factor {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0) : A.natDegree = N := by
  conv_lhs => rw [hA]
  rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hAn), nodeProduct_degree, Fintype.card_fin]

theorem nodeOmit_degree_lt {N : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    (nodeOmit a i).natDegree < N := by
  unfold nodeOmit
  rw [natDegree_prod_of_monic (s := Finset.univ.erase i) (f := fun j ↦ X-C (a j))
    (fun _ _ ↦ monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have := i.isLt
  omega

/-- The exact quotient and its affine slope, for all points away from the nodes. -/
theorem real_affine_fractions {N : ℕ} {A B : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0) (ha : Function.Injective a)
    (hd : B.natDegree ≤ N + 1) :
    ∃ d₀ d₁ : ℝ, A.leadingCoeff*d₁ = B.coeff (N+1) ∧
      (B.natDegree ≤ N → A.leadingCoeff*d₀ = B.coeff N ∧ d₁=0) ∧
      ∀ x : ℝ, (∀ j, x ≠ a j) →
        B.eval x/A.eval x = d₀+d₁*x+∑ j, residue A B a j/(x-a j) := by
  obtain ⟨Q,hQ,hEq⟩ := partialFraction_polynomial hAn ha hA (by simpa using hd)
  have hdeg : A.natDegree = N := degree_of_node_factor hA hAn
  have hq : Q = C (Q.coeff 0)+C (Q.coeff 1)*X := by
    ext j
    rcases j with _ | _ | j
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j+2)]
      simp [show j+1+1 ≠ 0 by omega, show j+1+1 ≠ 1 by omega]
  have hhigh (j : ℕ) (hj : N ≤ j) :
      B.coeff j = (A*Q).coeff j := by
    conv_lhs => rw [hEq]
    rw [coeff_add, finsetSum_coeff]
    have hzero : ∑ i, (C (A.leadingCoeff*residue A B a i)*nodeOmit a i).coeff j=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        ((nodeOmit_degree_lt a i).trans_le hj), mul_zero]
    rw [hzero,add_zero]
  have hs (j : ℕ) :
      (A*Q).coeff (j+1) = A.coeff (j+1)*Q.coeff 0+A.coeff j*Q.coeff 1 := by
    conv_lhs => rw [hq]
    rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_C]
  refine ⟨Q.coeff 0,Q.coeff 1, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hhigh (N+1) (by omega), hs,
      coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < N+1), zero_mul, zero_add,
      ← hdeg, coeff_natDegree]
  · intro hB
    have h := hhigh (N+1) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < N+1), hs,
      coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < N+1), zero_mul, zero_add,
      ← hdeg, coeff_natDegree] at h
    have h1 : Q.coeff 1=0 := (mul_eq_zero.mp h.symm).resolve_left
      (leadingCoeff_ne_zero.mpr hAn)
    have hQ' : Q = C (Q.coeff 0) := by
      conv_lhs => rw [hq]
      rw [h1,map_zero,zero_mul,add_zero]
    refine ⟨?_,h1⟩
    rw [hhigh N le_rfl, hQ', coeff_mul_C, ← hdeg, coeff_natDegree]
    simp
  · rw [partialFraction_eval hA hEq (eval_ne_of_node_factor hA hAn hx)]
    conv_lhs => rw [hq]
    simp

/-- The Euler derivative of the original quotient equals the signed
sum of the inverse squared distances to its poles. -/
theorem quotient_euler_of_fractions {N : ℕ} {A B : ℝ[X]} {a : Fin N → ℝ}
    {d₀ d₁ : ℝ} (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0)
    (h : ∀ x : ℝ, (∀ j, x ≠ a j) →
      B.eval x/A.eval x = d₀+d₁*x+∑ j, residue A B a j/(x-a j))
    {x : ℝ} (hx : ∀ j, x ≠ a j) :
    (B.derivative.eval x*A.eval x-B.eval x*A.derivative.eval x)/(A.eval x)^2 =
      d₁-∑ j, residue A B a j/(x-a j)^2 := by
  have hder := (B.hasDerivAt x).div (A.hasDerivAt x) (eval_ne_of_node_factor hA hAn hx)
  have hlin : HasDerivAt (fun y : ℝ ↦ d₀+d₁*y) d₁ x := by
    simpa using ((hasDerivAt_id x).const_mul d₁).const_add d₀
  have hs (j : Fin N) :
      HasDerivAt (fun y ↦ residue A B a j/(y-a j)) (-(residue A B a j)/(x-a j)^2) x := by
    have hd := (hasDerivAt_id x).sub_const (a j)
    convert (hasDerivAt_const x (residue A B a j)).div hd (sub_ne_zero.mpr (hx j)) using 1
    simp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hs j)
  have hfrac := hlin.add hsum
  have he : (fun y ↦ B.eval y/A.eval y) =ᶠ[nhds x]
      (fun y ↦ d₀+d₁*y+∑ j, residue A B a j/(y-a j)) := by
    have hu : IsOpen {y : ℝ | ∀ j, y ≠ a j} := by
      have hh : {y : ℝ | ∀ j, y ≠ a j} = ⋂ j, ({a j}ᶜ : Set ℝ) := by
        ext y
        simp
      rw [hh]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_compl_singleton
    have he : ∀ᶠ y in nhds x, y ∈ {y : ℝ | ∀ j, y ≠ a j} := hu.mem_nhds hx
    exact he.mono fun y hy ↦ h y hy
  have hh := (hder.congr_of_eventuallyEq he.symm).unique hfrac
  simpa only [neg_div, Finset.sum_neg_distrib, sub_eq_add_neg] using hh

end
end SPR.General.RadiusBound
