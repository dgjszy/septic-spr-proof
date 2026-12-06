import SPR.N7.SinglePoleBaseline
import SPR.N7.SinglePolePriceNumerator

/-!
# Exact width moments at the surviving contact

The top two spectral coefficients identify the high coefficients
of the early residual. Evaluation and differentiation at one
then give the scalar moment equation on the same width.
-/

namespace SPR.N7

open Polynomial

/-- The two high coefficients of the early quadratic residual
come from the same ordinary cubic width. -/
theorem singlePole_residual_high_coefficients {u l m v : ℝ} {H I U : ℝ[X]}
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hs : (1 - X) ^ 2 * H + singlePoleReference u v * U =
      singlePoleContactPair l m ^ 2 * I) :
    I.coeff 2 = U.coeff 3 ∧
      I.coeff 1 = U.coeff 2 + (2 * (l + m) - u - v) * U.coeff 3 := by
  let T : ℝ[X] := X * ((X - C u) * (X - C v))
  let G : ℝ[X] := (X - C l) * (X - C m)
  let A := (1 - X) ^ 2 * H
  let P : ℝ[X] :=
    C ((l + m) ^ 2 + 2 * (l * m)) * X ^ 2 -
      C (2 * (l * m) * (l + m)) * X + C ((l * m) ^ 2)
  have hA : A.natDegree ≤ 4 := by
    have h₁ : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    have h₂ : ((1 - X : ℝ[X]) ^ 2).natDegree ≤ 2 := by rw [natDegree_pow]; omega
    exact natDegree_mul_le.trans (add_le_add h₂ hH)
  have hP : P.natDegree ≤ 2 := by unfold P; compute_degree
  have hPI : (P * I).natDegree ≤ 4 := natDegree_mul_le.trans (add_le_add hP hI)
  have hT : T = X ^ 3 - C (u + v) * X ^ 2 + C (u * v) * X := by
    unfold T
    rw [map_add, map_mul]
    ring
  have hG : G ^ 2 = X ^ 4 - C (2 * (l + m)) * X ^ 3 + P := by
    unfold G P
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hS : A + T * U = G ^ 2 * I := by
    unfold A T G singlePoleReference singlePoleContactPair at *
    simpa only [mul_assoc] using hs
  have h₆ := congrArg (fun P : ℝ[X] ↦ P.coeff 6) hS
  have h₅ := congrArg (fun P : ℝ[X] ↦ P.coeff 5) hS
  rw [hT, hG, add_mul, sub_mul, add_mul, sub_mul] at h₆ h₅
  change (A + (X ^ 3 * U - C (u + v) * X ^ 2 * U +
    C (u * v) * X * U)).coeff 6 =
      (X ^ 4 * I - C (2 * (l + m)) * X ^ 3 * I + P * I).coeff 6 at h₆
  change (A + (X ^ 3 * U - C (u + v) * X ^ 2 * U +
    C (u * v) * X * U)).coeff 5 =
      (X ^ 4 * I - C (2 * (l + m)) * X ^ 3 * I + P * I).coeff 5 at h₅
  have hU₄ : U.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (hU.trans_lt (by decide))
  have hU₅ : U.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (hU.trans_lt (by decide))
  have hI₃ : I.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hI.trans_lt (by decide))
  simp only [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul] at h₆ h₅
  norm_num at h₆ h₅
  simp only [hU₄, hU₅, hI₃, mul_zero, sub_zero, add_zero, zero_add,
    coeff_eq_zero_of_natDegree_lt (hA.trans_lt (show 4 < 5 by decide)),
    coeff_eq_zero_of_natDegree_lt (hA.trans_lt (show 4 < 6 by decide)),
    coeff_eq_zero_of_natDegree_lt (hPI.trans_lt (show 4 < 5 by decide)),
    coeff_eq_zero_of_natDegree_lt (hPI.trans_lt (show 4 < 6 by decide))] at h₆ h₅
  refine ⟨h₆.symm, ?_⟩
  rw [← h₆] at h₅
  linarith only [h₅]


/-- The leading two coefficients of the actual normalized spectrum
come from its ordinary width. -/
theorem SinglePoleBaseline.residual_high_coefficients (E : SinglePoleBaseline) :
    E.I.coeff 2 = E.U.coeff 3 ∧
      E.I.coeff 1 = E.U.coeff 2 + (2 * (E.l + E.m) - E.u - E.v) * E.U.coeff 3 := by
  apply singlePole_residual_high_coefficients E.H_degree E.I_degree E.U_degree
  simpa only [singlePoleReference, singlePoleContactPair, mul_assoc] using E.spectrum

private theorem derivative_eval_one_coeffs {P : ℝ[X]} (hP : P.natDegree ≤ 3) :
    P.derivative.eval 1 = P.coeff 1 + 2 * P.coeff 2 + 3 * P.coeff 3 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
  simp [Finset.sum_range_succ, derivative_add]
  ring

/-- The derivative at one gives the exact linear-moment equation
on the normalized ordinary width. -/
theorem SinglePoleBaseline.width_moment_equation (E : SinglePoleBaseline) :
    let a := 1 / (1 - E.l)
    let b := 1 / (1 - E.m)
    let k := 1 / (1 - E.u)
    let γ := 1 / (1 - E.v)
    let P := a ^ 2 * b ^ 2
    let μ := E.U.coeff 1 + 2 * E.U.coeff 2 + 3 * E.U.coeff 3
    γ * (P - (k * E.U.coeff 2 + (4 * k + 1 - 2 * k / a - 2 * k / b) * E.U.coeff 3)) =
      P * (2 * (a + b) - 1 - k - μ) + k * E.U.coeff 3 := by
  let L := 1 - E.l
  let M := 1 - E.m
  let U := 1 - E.u
  let V := 1 - E.v
  let a := 1 / L
  let b := 1 / M
  let k := 1 / U
  let γ := 1 / V
  let P := a ^ 2 * b ^ 2
  let μ := E.U.coeff 1 + 2 * E.U.coeff 2 + 3 * E.U.coeff 3
  have hL : 0 < L := sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one))
  have hM : 0 < M := sub_pos.mpr (E.m_v.trans E.v_one)
  have hU : 0 < U := sub_pos.mpr (E.u_l.trans (E.l_m.trans (E.m_v.trans E.v_one)))
  have hV : 0 < V := sub_pos.mpr E.v_one
  have ha : 0 < a := one_div_pos.mpr hL
  have hb : 0 < b := one_div_pos.mpr hM
  have hk : 0 < k := one_div_pos.mpr hU
  have hγ : 0 < γ := one_div_pos.mpr hV
  have hP : 0 < P := mul_pos (pow_pos ha _) (pow_pos hb _)
  have h := congrArg (eval 1) E.spectrum
  simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_one, eval_X, eval_C,
    sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_mul, E.U_at_one, mul_one] at h
  have hEq : U * V = (L * M) ^ 2 * E.I.eval 1 := h
  have hIval : E.I.eval 1 = U * V / (L * M) ^ 2 :=
    (eq_div_iff (pow_ne_zero _ (mul_ne_zero hL.ne' hM.ne'))).mpr
      (by simpa only [mul_comm] using hEq.symm)
  have hd := congrArg (fun Q : ℝ[X] ↦ Q.derivative.eval 1) E.spectrum
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
    derivative_one, derivative_C, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
    eval_one, eval_zero, E.U_at_one] at hd
  norm_num at hd
  have hder : (U * V) + (U + V) + U * V * μ =
      2 * (L * M) * (L + M) * E.I.eval 1 + (L * M) ^ 2 * E.I.derivative.eval 1 := by
    have hdU : E.U.derivative.eval 1 = μ := derivative_eval_one_coeffs E.U_degree
    rw [hdU] at hd
    change (1 - E.u) * (1 - E.v) + ((1 - E.u) + (1 - E.v)) +
        (1 - E.u) * (1 - E.v) * μ =
      2 * ((1 - E.l) * (1 - E.m)) * ((1 - E.l) + (1 - E.m)) * E.I.eval 1 +
        ((1 - E.l) * (1 - E.m)) ^ 2 * E.I.derivative.eval 1
    linarith only [hd]
  have hG : 2 * (L * M) * (L + M) * E.I.eval 1 = 2 * (a + b) * U * V := by
    rw [hIval]
    unfold a b
    field_simp [hL.ne', hM.ne']
    ring
  have hIder : E.I.derivative.eval 1 =
      E.U.coeff 2 + (4 + 1 / k - 2 / a - 2 / b + 1 / γ) * E.U.coeff 3 := by
    have hI₃ : E.I.coeff 3 = 0 :=
      coeff_eq_zero_of_natDegree_lt (E.I_degree.trans_lt (by decide))
    obtain ⟨hI₂, hI₁⟩ := E.residual_high_coefficients
    rw [derivative_eval_one_coeffs (E.I_degree.trans (by decide : 2 ≤ 3)), hI₃, hI₂, hI₁]
    unfold a b k γ L M U V
    simp [div_eq_mul_inv]
    ring
  have hscaled : 1 + k + γ + μ = 2 * (a + b) +
      k * γ / P * E.I.derivative.eval 1 := by
    have hkU : k * U = 1 := by unfold k; exact (one_div_mul_cancel hU.ne')
    have hγV : γ * V = 1 := by unfold γ; exact (one_div_mul_cancel hV.ne')
    have hPa : P * (L * M) ^ 2 = 1 := by
      unfold P a b
      field_simp [hL.ne', hM.ne']
    rw [hG] at hder
    have he := congrArg (fun t : ℝ ↦ (k * γ) * t) hder
    dsimp only at he
    have hK : k * γ * (U * V) = 1 := by
      calc
        _ = (k * U) * (γ * V) := by ring
        _ = _ := by rw [hkU, hγV, one_mul]
    have hLHS : k * γ * (U * V + (U + V) + U * V * μ) = 1 + k + γ + μ := by
      calc
        _ = k * γ * (U * V) + γ * (k * U) + k * (γ * V) + k * γ * (U * V) * μ := by ring
        _ = _ := by rw [hK, hkU, hγV]; ring
    rw [hLHS] at he
    have hRHS : k * γ * (2 * (a + b) * U * V + (L * M) ^ 2 * E.I.derivative.eval 1) =
        2 * (a + b) + k * γ / P * E.I.derivative.eval 1 := by
      have hInv : (L * M) ^ 2 = 1 / P := by
        apply (eq_div_iff hP.ne').mpr
        rwa [mul_comm]
      rw [hInv]
      calc
        _ = 2 * (a + b) * (k * γ * (U * V)) + k * γ / P * E.I.derivative.eval 1 := by ring
        _ = _ := by rw [hK, mul_one]
    exact he.trans hRHS
  rw [hIder] at hscaled
  have hmom := congrArg (fun t : ℝ ↦ t * P) hscaled
  have hg : γ * (P - (k * E.U.coeff 2 + (4 * k + 1 - 2 * k / a - 2 * k / b) * E.U.coeff 3)) =
      P * (2 * (a + b) - 1 - k - μ) + k * E.U.coeff 3 := by
    field_simp [hP.ne', ha.ne', hb.ne', hk.ne', hγ.ne'] at hmom ⊢
    nlinarith only [hmom]
  exact hg

end SPR.N7
