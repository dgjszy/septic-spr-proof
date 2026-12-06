import SPR.N7.SinglePoleMotionDirection

/-!
# Reconstructing a single-pole spectrum from the ordinary width

The first derivative at the surviving contact is the only
compatibility condition once the leading two coefficients and
the value there have fixed the early residual. The late residual
is then the exact quadratic quotient by the squared contact.
-/

namespace SPR.N7

open Polynomial

/-- The early residual fixed by the leading coefficients and the
value at one of a normalized full spectrum. -/
noncomputable def singlePoleEarlyFromWidth (u l m v : ℝ) (U : ℝ[X]) : ℝ[X] :=
  let a := (1 - l) * (1 - m)
  let i₂ := U.coeff 3
  let i₁ := U.coeff 2 + (2 * (l + m) - u - v) * i₂
  let i₀ := (1 - u) * (1 - v) / a ^ 2 - i₁ - i₂
  C i₀ + C i₁ * X + C i₂ * X ^ 2

/-- The four ordinary coefficients specify the early residual
and its two high coefficients, including all degree degeneracies. -/
theorem singlePoleEarlyFromWidth_data (u l m v : ℝ) (U : ℝ[X]) :
    let I := singlePoleEarlyFromWidth u l m v U
    I.natDegree ≤ 2 ∧
      I.eval 1 = (1 - u) * (1 - v) / ((1 - l) * (1 - m)) ^ 2 ∧
      I.coeff 1 = U.coeff 2 + (2 * (l + m) - u - v) * U.coeff 3 ∧
      I.coeff 2 = U.coeff 3 := by
  unfold singlePoleEarlyFromWidth
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C _).trans_le (by decide : 0 ≤ 2)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp
    ring
  · simp [coeff_add, coeff_C_mul, coeff_X_pow]
  · simp [coeff_add, coeff_C_mul, coeff_X_pow]

/-- The last residual is read from three coefficients of the
exact quotient. This form is polynomial in all spectral data. -/
noncomputable def singlePoleLateFromWidth (u l m v : ℝ) (U : ℝ[X]) : ℝ[X] :=
  let I := singlePoleEarlyFromWidth u l m v U
  let W := singlePoleContactPair l m ^ 2 * I - singlePoleReference u v * U
  C (W.coeff 0) + C (W.coeff 3 + 2 * W.coeff 4) * X + C (W.coeff 4) * X ^ 2

private theorem real_quadratic_of_coeffs {H : ℝ[X]} (hH : H.natDegree ≤ 2) :
    H = C (H.coeff 0) + C (H.coeff 1) * X + C (H.coeff 2) * X ^ 2 := by
  conv_lhs => rw [H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

/-- Normalized ordinary width and the exact balance suffice for
the spectral equality. The construction works at a coinciding
first pole and early contact. -/
theorem singlePole_reconstruct_spectrum (P : SinglePoleMotionParameters)
    {u v : ℝ} {U : ℝ[X]}
    (hU : U.natDegree ≤ 3) (h₁ : U.eval 1 = 1)
    (h₁c : U.coeff 1 = P.w₁) (h₂c : U.coeff 2 = P.w₂) (h₃c : U.coeff 3 = P.w₃)
    (hbal : P.balance u v = 0) :
    let I := singlePoleEarlyFromWidth u P.l P.m v U
    let H := singlePoleLateFromWidth u P.l P.m v U
    I.natDegree ≤ 2 ∧ H.natDegree ≤ 2 ∧
      (1 - X) ^ 2 * H + singlePoleReference u v * U =
        singlePoleContactPair P.l P.m ^ 2 * I := by
  let l := P.l
  let m := P.m
  let a := P.A
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  let I := singlePoleEarlyFromWidth u l m v U
  let W := G ^ 2 * I - T * U
  let H := singlePoleLateFromWidth u l m v U
  let L := 1 - l
  let M := 1 - m
  obtain ⟨hI, hI₁, hIc₁, hIc₂⟩ := singlePoleEarlyFromWidth_data u l m v U
  change I.coeff 1 = _ at hIc₁
  change I.coeff 2 = _ at hIc₂
  have hL : 0 < L := sub_pos.mpr (P.l_m.trans P.m_one)
  have hM : 0 < M := sub_pos.mpr P.m_one
  have ha : 0 < a := P.scales_pos.1
  have hGa : G.eval 1 = a := by
    unfold G singlePoleContactPair a SinglePoleMotionParameters.A
    simp [l, m]
  have hGa' : G.derivative.eval 1 = L + M := by
    unfold G singlePoleContactPair L M
    simp [derivative_mul, derivative_sub]
    ring
  have hTa : T.eval 1 = (1 - u) * (1 - v) := by simp [T, singlePoleReference]
  have hTa' : T.derivative.eval 1 = (1 - u) * (1 - v) + (2 - u - v) := by
    simp [T, singlePoleReference, derivative_mul, derivative_sub]
    ring
  have hW₀ : W.eval 1 = 0 := by
    unfold W
    rw [eval_sub, eval_mul, eval_mul, eval_pow, hGa, hI₁, hTa, h₁, mul_one]
    change a ^ 2 * ((1 - u) * (1 - v) / a ^ 2) - (1 - u) * (1 - v) = 0
    field_simp [ha.ne']
    ring
  have hderiv {Q : ℝ[X]} (hQ : Q.natDegree ≤ 3) :
      Q.derivative.eval 1 = Q.coeff 1 + 2 * Q.coeff 2 + 3 * Q.coeff 3 := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
    simp [Finset.sum_range_succ, derivative_add]
    ring
  have hW₁ : W.derivative.eval 1 = 0 := by
    unfold W
    have hival : I.eval 1 = (1 - u) * (1 - v) / a ^ 2 := hI₁
    simp only [derivative_sub, derivative_mul, derivative_pow, eval_sub, eval_add, eval_mul,
      eval_pow, eval_C, Nat.cast_ofNat, Nat.reduceSub, pow_one, hGa, hGa', hival, hTa, hTa',
      h₁, mul_one]
    rw [hderiv (hI.trans (by decide : 2 ≤ 3)), hderiv hU, hIc₁, hIc₂,
      coeff_eq_zero_of_natDegree_lt (hI.trans_lt (by decide : 2 < 3)), h₁c, h₂c, h₃c]
    change 2 * a * (L + M) * ((1 - u) * (1 - v) / a ^ 2) +
      a ^ 2 * (P.w₂ + (2 * (l + m) - u - v) * P.w₃ + 2 * P.w₃ + 3 * 0) -
      ((1 - u) * (1 - v) + (2 - u - v) +
        (1 - u) * (1 - v) * (P.w₁ + 2 * P.w₂ + 3 * P.w₃)) = 0
    have he : 2 * a * (L + M) * ((1 - u) * (1 - v) / a ^ 2) =
        2 * (1 / L + 1 / M) * (1 - u) * (1 - v) := by
      change 2 * (L * M) * (L + M) * ((1 - u) * (1 - v) / (L * M) ^ 2) = _
      field_simp [hL.ne', hM.ne']
      ring
    rw [he]
    unfold SinglePoleMotionParameters.balance SinglePoleMotionParameters.D
      SinglePoleMotionParameters.B SinglePoleMotionParameters.C at hbal
    change (2 * (1 / L + 1 / M) - 1 - (P.w₁ + 2 * P.w₂ + 3 * P.w₃)) *
      (1 - u) * (1 - v) + (1 - a ^ 2 * P.w₃) * (u + v) +
      a ^ 2 * (P.w₂ + (2 * (l + m) + 2) * P.w₃) - 2 = 0 at hbal
    linear_combination hbal
  have hG : G ^ 2 = X ^ 4 - C (2 * (l + m)) * X ^ 3 +
      (C ((l + m) ^ 2 + 2 * (l * m)) * X ^ 2 -
        C (2 * (l * m) * (l + m)) * X + C ((l * m) ^ 2)) := by
    unfold G singlePoleContactPair
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hT : T = X ^ 3 - C (u + v) * X ^ 2 + C (u * v) * X := by
    unfold T singlePoleReference
    rw [map_add,map_mul]
    ring
  let R := C ((l + m) ^ 2 + 2 * (l * m)) * X ^ 2 -
    C (2 * (l * m) * (l + m)) * X + C ((l * m) ^ 2)
  have hR : R.natDegree ≤ 2 := by unfold R; compute_degree
  have hRI : (R * I).natDegree ≤ 4 := natDegree_mul_le.trans (add_le_add hR hI)
  have hGn : (G ^ 2).natDegree ≤ 4 := by unfold G singlePoleContactPair; compute_degree
  have hTn : T.natDegree ≤ 3 := by unfold T singlePoleReference; compute_degree
  have hW : W.natDegree ≤ 6 := (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (add_le_add hGn hI))
      (natDegree_mul_le.trans (add_le_add hTn hU)))
  have hcoeff (j : ℕ) (hj : j = 5 ∨ j = 6) : W.coeff j = 0 := by
    change (G ^ 2 * I - T * U).coeff j = 0
    have hg : G ^ 2 * I = X ^ 4 * I - C (2 * (l + m)) * X ^ 3 * I + R * I := by
      rw [hG]
      change (X ^ 4 - C (2 * (l + m)) * X ^ 3 + R) * I = _
      ring
    have ht : T * U = X ^ 3 * U - C (u + v) * X ^ 2 * U + C (u * v) * X * U := by
      rw [hT]
      ring
    rw [hg, ht]
    change ((X ^ 4 * I - C (2 * (l + m)) * X ^ 3 * I + R * I) -
      (X ^ 3 * U - C (u + v) * X ^ 2 * U + C (u * v) * X * U)).coeff j = 0
    have hU₄ : U.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (hU.trans_lt (by decide))
    have hU₅ : U.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (hU.trans_lt (by decide))
    have hI₃ : I.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hI.trans_lt (by decide))
    rcases hj with rfl | rfl <;>
      simp only [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul] <;>
      norm_num <;> simp only [hU₄, hU₅, hI₃, mul_zero, sub_zero, add_zero, zero_add,
        coeff_eq_zero_of_natDegree_lt (hRI.trans_lt (show 4 < 5 by decide)),
        coeff_eq_zero_of_natDegree_lt (hRI.trans_lt (show 4 < 6 by decide)), hIc₁, hIc₂] <;> ring
  have hWd : W.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases h : j ≤ 6
    · exact hcoeff j (by omega)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨Q, hQ⟩ := square_one_sub_dvd_of_jets hW₀ hW₁
  have hOne : ((1 - X : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, show (1 - X : ℝ[X]) = -(X - C (1 : ℝ)) by simp, natDegree_neg,
      natDegree_X_sub_C]
  have hQd : Q.natDegree ≤ 2 := by
    by_cases he : Q = 0
    · simp [he]
    rw [hQ, natDegree_mul (by intro ht; rw [ht, natDegree_zero] at hOne; omega) he, hOne] at hWd
    omega
  have hH : H = Q := by
    unfold H singlePoleLateFromWidth
    change C (W.coeff 0) + C (W.coeff 3 + 2 * W.coeff 4) * X +
      C (W.coeff 4) * X ^ 2 = Q
    have hshape : (1 - X : ℝ[X]) ^ 2 = X ^ 2 - C 2 * X + 1 := by
      rw [map_ofNat]
      ring
    have hQ₃ : Q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hQd.trans_lt (by decide))
    have hQ₄ : Q.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (hQd.trans_lt (by decide))
    rw [hQ, hshape, add_mul, sub_mul, one_mul]
    have h₀ : (X ^ 2 * Q - C 2 * X * Q + Q).coeff 0 = Q.coeff 0 := by
      simp [coeff_add, coeff_sub, mul_assoc]
    have h₃ : (X ^ 2 * Q - C 2 * X * Q + Q).coeff 3 = Q.coeff 1 - 2 * Q.coeff 2 := by
      simp [coeff_add, coeff_sub, mul_assoc, coeff_X_pow_mul', coeff_C_mul, coeff_X_mul, hQ₃]
    have h₄ : (X ^ 2 * Q - C 2 * X * Q + Q).coeff 4 = Q.coeff 2 := by
      simp [coeff_add, coeff_sub, mul_assoc, coeff_X_pow_mul', coeff_C_mul, coeff_X_mul, hQ₃, hQ₄]
    rw [h₀, h₃, h₄, sub_add_cancel]
    exact (real_quadratic_of_coeffs hQd).symm
  change I.natDegree ≤ 2 ∧ H.natDegree ≤ 2 ∧ _
  refine ⟨hI, ?_, ?_⟩
  · rw [hH]
    exact hQd
  · change (1 - X) ^ 2 * H + T * U = G ^ 2 * I
    rw [hH]
    change G ^ 2 * I - T * U = (1 - X) ^ 2 * Q at hQ
    linear_combination -hQ

end SPR.N7
