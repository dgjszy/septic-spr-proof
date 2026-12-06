import SPR.N7.SinglePolePureMidpoint

/-!
# Exact polynomial coefficients on the pure-cubic face

Comparing the three upper spectral powers and the origin gives
the corresponding lower residual coefficients. The same price
identity gives its quadratic coefficients in the physical chart.
-/

namespace SPR.N7

open Polynomial

/-- The composite residual and price coefficient formulas for
ordinary width equal to the unit cubic. -/
theorem singlePole_pure_cubic_coefficients {u l m v : ℝ} {H I N : ℝ[X]}
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hN : N.natDegree ≤ 2)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * X ^ 3 = singlePoleContactPair l m ^ 2 * I)
    (hP : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I) - singlePoleReference u v * singlePoleAffine (a * I.coeff 2) = (1 - X) * N) :
    let a := (1 - l) * (1 - m)
    let S := l + m
    let p := l * m
    let σ := u + v
    let w := u * v
    I.coeff 2 = 1 ∧ I.coeff 1 = 2 * S - σ ∧
    H.coeff 2 = I.coeff 0 - 3 * S ^ 2 + 2 * p + 2 * S * σ - w ∧
    H.coeff 1 = 2 * (1 - S) * H.coeff 2 - 4 * S ^ 3 + 6 * p * S +
      (3 * S ^ 2 - 2 * p) * σ - 2 * S * w ∧
    H.coeff 0 = p ^ 2 * I.coeff 0 ∧
    N.coeff 2 = 1 - (1 + S) * a ∧
    N.coeff 1 = a * ((p - S) * I.coeff 0 + p * I.coeff 1) - w * (1 - a) ∧
    N.coeff 0 = a * p * I.coeff 0 := by
  let a := (1 - l) * (1 - m)
  let S := l + m
  let p := l * m
  let σ := u + v
  let w := u * v
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  have hU : (X ^ 3 : ℝ[X]).natDegree ≤ 3 := by simp
  obtain ⟨hI₂, hI₁⟩ := singlePole_residual_high_coefficients hH hI hU hS
  have hi₂ : I.coeff 2 = 1 := by simpa [coeff_X_pow] using hI₂
  have hi₁ : I.coeff 1 = 2 * S - σ := by
    simp [coeff_X_pow] at hI₁
    unfold S σ
    linarith only [hI₁]
  have hG : G = X ^ 2 - C S * X + C p := by
    unfold G singlePoleContactPair S p
    rw [map_add, map_mul]
    ring
  have hG₂ : G ^ 2 = X ^ 4 - C (2 * S) * X ^ 3 + C (S ^ 2 + 2 * p) * X ^ 2 -
      C (2 * S * p) * X + C (p ^ 2) := by
    rw [hG]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hG₁ : G.eval 1 = a := by simp [G, singlePoleContactPair, a]
  have hT : T = X ^ 3 - C σ * X ^ 2 + C w * X := by
    unfold T singlePoleReference σ w
    rw [map_add, map_mul]
    ring
  have hL : (1 - X : ℝ[X]) ^ 2 = X ^ 2 - C 2 * X + 1 := by rw [map_ofNat]; ring
  have hH₀ : H.coeff 0 = p ^ 2 * I.coeff 0 := by
    have h := congrArg (eval (0 : ℝ)) hS
    change ((1 - X) ^ 2 * H + T * X ^ 3).eval 0 = (G ^ 2 * I).eval 0 at h
    rw [hT, hG] at h
    norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at h
    simpa only [coeff_zero_eq_eval_zero] using h
  have hH₃ : H.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hH.trans_lt (by decide))
  have hH₄ : H.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (hH.trans_lt (by decide))
  have hI₃ : I.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hI.trans_lt (by decide))
  have hI₄ : I.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (hI.trans_lt (by decide))
  have hH₄id : H.coeff 2 + w =
      I.coeff 0 - 2 * S * I.coeff 1 + (S ^ 2 + 2 * p) * I.coeff 2 := by
    have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff 4) hS
    change ((1 - X) ^ 2 * H + T * X ^ 3).coeff 4 = (G ^ 2 * I).coeff 4 at h
    rw [hL, mul_comm T, hT, hG₂] at h
    simp only [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', coeff_X_mul, coeff_X, coeff_C] at h
    norm_num [hH₃, hH₄, hI₃, hI₄] at h
    linarith only [h]
  have hH₃id : H.coeff 1 - 2 * H.coeff 2 =
      -2 * S * I.coeff 0 + (S ^ 2 + 2 * p) * I.coeff 1 - 2 * S * p * I.coeff 2 := by
    have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff 3) hS
    change ((1 - X) ^ 2 * H + T * X ^ 3).coeff 3 = (G ^ 2 * I).coeff 3 at h
    rw [hL, mul_comm T, hT, hG₂] at h
    simp only [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', coeff_X_mul, coeff_X, coeff_C] at h
    norm_num [hH₃, hI₃] at h
    linarith only [h]
  have hh₂ : H.coeff 2 = I.coeff 0 - 3 * S ^ 2 + 2 * p + 2 * S * σ - w := by
    rw [hi₁, hi₂] at hH₄id
    nlinarith only [hH₄id]
  have hh₁ : H.coeff 1 = 2 * (1 - S) * H.coeff 2 - 4 * S ^ 3 + 6 * p * S +
      (3 * S ^ 2 - 2 * p) * σ - 2 * S * w := by
    rw [hi₁, hi₂] at hH₃id
    nlinarith only [hH₃id, congrArg (fun t : ℝ ↦ (2 * S) * t) hh₂]
  have hpEq : C a * (G * I) - T * (C (1 - a) + C a * X) = (1 - X) * N := by
    change C (G.eval 1) * (G * I) - T * singlePoleAffine (G.eval 1 * I.coeff 2) = (1 - X) * N at hP
    rw [hG₁, hi₂, mul_one, singlePoleAffine] at hP
    exact hP
  have hN₀ : N.coeff 0 = a * p * I.coeff 0 := by
    have h := congrArg (eval (0 : ℝ)) hpEq
    rw [hG, hT] at h
    norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at h
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
    linarith only [h]
  have hN₁ : N.coeff 1 = a * ((p - S) * I.coeff 0 + p * I.coeff 1) - w * (1 - a) := by
    have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff 1) hpEq
    rw [hG, hT] at h
    simp only [mul_add, add_mul, sub_mul, mul_sub, one_mul, mul_assoc, coeff_sub, coeff_add,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_C, coeff_X] at h
    norm_num [mul_comm, mul_left_comm, mul_assoc] at h
    nlinarith only [h, hN₀]
  have hN₃ : N.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hN.trans_lt (by decide))
  have hN₂ : N.coeff 2 = 1 - (1 + S) * a := by
    have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff 3) hpEq
    rw [hG, hT] at h
    simp only [mul_add, add_mul, sub_mul, mul_sub, one_mul, mul_assoc, coeff_sub, coeff_add,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_X, coeff_C] at h
    norm_num [hN₃, hI₃, hi₂, hi₁, mul_comm, mul_left_comm, mul_assoc] at h
    nlinarith only [h]
  exact ⟨hi₂, hi₁, hh₂, hh₁, hH₀, hN₂, hN₁, hN₀⟩

end SPR.N7
