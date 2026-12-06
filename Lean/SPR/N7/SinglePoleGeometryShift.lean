import SPR.N7.SinglePoleMotionChart

/-!
# Separating the two contacts while holding the early spectrum fixed

At fixed reference poles and early residual, add a multiple of
(1-X) to the double-contact polynomial. Exact division supplies
a quadratic lower residual and the prescribed change of the
ordinary width and price.
-/

namespace SPR.N7

open Polynomial

/-- The fixed-early-spectrum variation keeps the exact spectral and
price identities for every real shift of the contact ratio. -/
theorem singlePole_geometry_shift {u l m v : ℝ} {H I U N : ℝ[X]}
    (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hI : I.natDegree ≤ 2) (hU : U.eval 1 = 1)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U = singlePoleContactPair l m ^ 2 * I)
    (hN : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I) - singlePoleReference u v * singlePoleAffine (a * I.coeff 2) = (1 - X) * N) :
    let G := singlePoleContactPair l m
    let T := singlePoleReference u v
    let a := G.eval 1
    let D := 1 / a - I.coeff 2
    ∃ J : ℝ[X], J.natDegree ≤ 2 ∧
      ∀ h : ℝ,
        let G' := G + C h * (1 - X)
        let H' := H + C (2 * h) * J + C (h ^ 2) * I
        let U' := U + C (2 * h) * (1 - X) * (C D + C (I.coeff 2) * X)
        let N' := N + C (a * h) * I
        (1 - X) ^ 2 * H' + T * U' = G' ^ 2 * I ∧ U'.eval 1 = 1 ∧
          C a * (G' * I) - T * singlePoleAffine (a * I.coeff 2) = (1 - X) * N' := by
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  let a := G.eval 1
  let z := I.coeff 2
  let D := 1 / a - z
  let V := C D + C z * X
  let S := G * I - T * V
  have ha : 0 < a := by
    simp only [a, G, singlePoleContactPair, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr (hlm.trans (hmv.trans hv))) (sub_pos.mpr (hmv.trans hv))
  have hIval : T.eval 1 = a ^ 2 * I.eval 1 := by
    have he := congrArg (eval (1 : ℝ)) hS
    change ((1 - X) ^ 2 * H + T * U).eval 1 = (G ^ 2 * I).eval 1 at he
    simpa only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
      zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, hU, mul_one] using he
  have hVval : V.eval 1 = 1 / a := by unfold V D; simp
  have hSval : S.eval 1 = 0 := by
    unfold S
    rw [eval_sub, eval_mul, eval_mul, hIval, hVval]
    change a * I.eval 1 - a ^ 2 * I.eval 1 * (1 / a) = 0
    field_simp [ha.ne']
    ring
  have hGm : G.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hTm : T.Monic := (monic_X.mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hGd : G.natDegree = 2 := by
    unfold G singlePoleContactPair
    rw [(monic_X_sub_C l).natDegree_mul (monic_X_sub_C m)]
    simp
  have hTd : T.natDegree = 3 := by
    unfold T singlePoleReference
    rw [(monic_X.mul (monic_X_sub_C u)).natDegree_mul (monic_X_sub_C v),
      monic_X.natDegree_mul (monic_X_sub_C u)]
    simp
  have hVd : V.natDegree ≤ 1 := by unfold V; compute_degree
  have hSd : S.natDegree ≤ 4 := (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (by rw [hGd]; omega))
    (natDegree_mul_le.trans (by rw [hTd]; omega)))
  have hS₄ : S.coeff 4 = 0 := by
    have h₁ : (G * I).coeff 4 = G.coeff 2 * I.coeff 2 := coeff_mul_add_eq_of_natDegree_le hGd.le hI
    have h₂ : (T * V).coeff 4 = T.coeff 3 * V.coeff 1 := coeff_mul_add_eq_of_natDegree_le hTd.le hVd
    have hG₂ : G.coeff 2 = 1 := by rw [← hGd, coeff_natDegree, hGm.leadingCoeff]
    have hT₃ : T.coeff 3 = 1 := by rw [← hTd, coeff_natDegree, hTm.leadingCoeff]
    unfold S
    rw [coeff_sub, h₁, h₂, hG₂, hT₃]
    unfold V z
    simp [coeff_add]
  have hSd' : S.natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases h : j = 4
    · simpa only [h] using hS₄
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hSval
  let J := -Q
  have hJ : S = (1 - X) * J := by
    rw [hQ]
    unfold J
    simp only [map_one]
    ring
  have hOne : (1 - X : ℝ[X]).natDegree = 1 := by
    rw [show (1 - X : ℝ[X]) = -(X - C (1 : ℝ)) by simp, natDegree_neg, natDegree_X_sub_C]
  have hJd : J.natDegree ≤ 2 := by
    by_cases hJ₀ : J = 0
    · simp [hJ₀]
    have hne : (1 - X : ℝ[X]) ≠ 0 := by intro he; rw [he, natDegree_zero] at hOne; omega
    rw [hJ, natDegree_mul hne hJ₀, hOne] at hSd'
    omega
  refine ⟨J, hJd, ?_⟩
  intro h
  change (1 - X) ^ 2 * (H + C (2 * h) * J + C (h ^ 2) * I) +
      T * (U + C (2 * h) * (1 - X) * V) = (G + C h * (1 - X)) ^ 2 * I ∧
    (U + C (2 * h) * (1 - X) * V).eval 1 = 1 ∧
    C a * ((G + C h * (1 - X)) * I) - T * singlePoleAffine (a * z) =
      (1 - X) * (N + C (a * h) * I)
  refine ⟨?_, ?_, ?_⟩
  · change G * I - T * V = (1 - X) * J at hJ
    simp only [map_mul, map_ofNat, map_pow]
    linear_combination hS - (2 * C h * (1 - X)) * hJ
  · simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, sub_self, mul_zero,
      zero_mul, add_zero, hU]
  · change C a * (G * I) - T * singlePoleAffine (a * z) = (1 - X) * N at hN
    rw [map_mul]
    linear_combination hN

end SPR.N7
