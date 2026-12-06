import SPR.N7.SinglePoleMotionSpectrum
import SPR.N7.SinglePolePriceNumerator

/-!
# The affine variation of the single-pole spectral identity

The variation of the early residual is linear. Removing the
reference variation cancels its top spectral coefficient.
The double zero at one then leaves a quadratic late variation.
-/

namespace SPR.N7

open Polynomial

/-- Vanishing value and first derivative at one give the squared
contact factor used in both spectral reconstruction and motion. -/
theorem square_one_sub_dvd_of_jets {W : ℝ[X]}
    (h₀ : W.eval 1 = 0) (h₁ : W.derivative.eval 1 = 0) : (1 - X) ^ 2 ∣ W := by
  have h₀' : X - C (1 : ℝ) ∣ W := dvd_iff_isRoot.mpr h₀
  obtain ⟨Q, hQ⟩ := h₀'
  have hQ' : Q.eval 1 = 0 := by
    rw [hQ] at h₁
    simpa [derivative_mul, derivative_sub] using h₁
  have hdiv := mul_dvd_mul_left (X - C (1 : ℝ)) (dvd_iff_isRoot.mpr hQ')
  have hswap : (1 - X : ℝ[X]) ^ 2 = (X - C (1 : ℝ)) ^ 2 := by simp only [map_one]; ring
  rw [hswap, pow_two, hQ]
  exact hdiv

/-- The direction of the two residuals satisfies the same spectral
identity, with the width and both physical double contacts fixed. -/
theorem SinglePoleBaseline.late_direction (E : SinglePoleBaseline) :
    let P := E.motionParameters
    ∃ H₁ : ℝ[X], H₁.natDegree ≤ 2 ∧
      (1 - X) ^ 2 * H₁ + P.referenceDirection * E.U =
        singlePoleContactPair E.l E.m ^ 2 * P.earlyDirection := by
  let P := E.motionParameters
  let A := P.A
  let L := 1 - E.l
  let M := 1 - E.m
  let k := P.productSlope
  let w := E.U.coeff 3
  let μ := E.U.coeff 1 + 2 * E.U.coeff 2 + 3 * E.U.coeff 3
  let G := singlePoleContactPair E.l E.m
  let I₁ := P.earlyDirection
  let T₁ := P.referenceDirection
  let W := G ^ 2 * I₁ - T₁ * E.U
  have hA : 0 < A := P.scales_pos.1
  have hD := P.scales_pos.2
  have hL : 0 < L := sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one))
  have hM : 0 < M := sub_pos.mpr (E.m_v.trans E.v_one)
  have hIA : I₁.eval 1 = -(1 - k) / A ^ 2 := by
    change (C (-(1 - k) / A ^ 2) + C w * (1 - X)).eval 1 = _
    simp
  have hId : I₁.derivative.eval 1 = -w := by
    change (C (-(1 - k) / A ^ 2) + C w * (1 - X)).derivative.eval 1 = _
    simp [derivative_mul, derivative_add, derivative_sub]
  have hTA : T₁.eval 1 = k - 1 := by
    change (X * (C k - X)).eval 1 = _
    simp
  have hTd : T₁.derivative.eval 1 = k - 2 := by
    change (X * (C k - X)).derivative.eval 1 = _
    simp [derivative_mul, derivative_sub]
    ring
  have hGA : G.eval 1 = A := by simp [G, singlePoleContactPair, A, P, SinglePoleMotionParameters.A,
    SinglePoleBaseline.motionParameters]
  have hGd : G.derivative.eval 1 = L + M := by
    simp [G, singlePoleContactPair, L, M, derivative_mul, derivative_sub]
    ring
  have hUder : E.U.derivative.eval 1 = μ := by
    conv_lhs => rw [E.U.as_sum_range_C_mul_X_pow' (n := 4) (by have := E.U_degree; omega)]
    simp [μ, Finset.sum_range_succ, derivative_add]
    ring
  have hrel : P.D * (1 - k) = P.C := by
    unfold k SinglePoleMotionParameters.productSlope
    field_simp [hD.ne']
    ring
  have hArel : 2 * A * (L + M) * (-(1 - k) / A ^ 2) =
      -(2 * (1 / L + 1 / M)) * (1 - k) := by
    change 2 * (L * M) * (L + M) * (-(1 - k) / (L * M) ^ 2) = _
    field_simp [hL.ne', hM.ne', hA.ne']
    ring
  have hW₀ : W.eval 1 = 0 := by
    unfold W
    rw [eval_sub, eval_mul, eval_pow, hGA, hIA, eval_mul, hTA, E.U_at_one]
    field_simp [hA.ne']
    ring
  have hW₁ : W.derivative.eval 1 = 0 := by
    unfold W
    simp only [derivative_sub, derivative_mul, derivative_pow, eval_sub, eval_add, eval_mul,
      eval_pow, eval_C, Nat.cast_ofNat, Nat.reduceSub, pow_one, hGA, hGd, hIA, hId, hTA,
      hTd, E.U_at_one, hUder, mul_one]
    rw [hArel]
    change (2 * (1 / L + 1 / M) - 1 - μ) * (1 - k) = 1 - A ^ 2 * w at hrel
    nlinarith only [hrel]
  have hGm : G.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hGdeg : (G ^ 2).natDegree = 4 := by
    unfold G singlePoleContactPair
    rw [natDegree_pow, (monic_X_sub_C E.l).natDegree_mul (monic_X_sub_C E.m)]
    simp
  have hIdeg : I₁.natDegree ≤ 1 := by
    change (C (-(1 - k) / A ^ 2) + C w * (1 - X)).natDegree ≤ 1
    compute_degree
  have hTdeg : T₁.natDegree ≤ 2 := by
    change (X * (C k - X)).natDegree ≤ 2
    compute_degree
  have hWdeg : W.natDegree ≤ 5 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
      (by rw [hGdeg]; omega)) (natDegree_mul_le.trans (add_le_add hTdeg E.U_degree)))
  have hW₅ : W.coeff 5 = 0 := by
    have hfirst := coeff_mul_add_eq_of_natDegree_le hGdeg.le hIdeg
    have hsecond := coeff_mul_add_eq_of_natDegree_le hTdeg E.U_degree
    unfold W
    rw [coeff_sub, show (G ^ 2 * I₁).coeff 5 = (G ^ 2).coeff 4 * I₁.coeff 1 from hfirst,
      show (T₁ * E.U).coeff 5 = T₁.coeff 2 * E.U.coeff 3 from hsecond,
      ← hGdeg, coeff_natDegree, (hGm.pow 2).leadingCoeff]
    change 1 * (C (-(1 - k) / A ^ 2) + C w * (1 - X)).coeff 1 -
      (X * (C k - X)).coeff 2 * w = 0
    simp [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_one]
  have hWdeg' : W.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he : n = 5
    · simpa [he] using hW₅
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨H₁, hH₁⟩ := square_one_sub_dvd_of_jets hW₀ hW₁
  have hs : ((1 - X : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, show (1 - X : ℝ[X]) = -(X - C (1 : ℝ)) by simp, natDegree_neg]
    rw [natDegree_X_sub_C]
  have hdeg : H₁.natDegree ≤ 2 := by
    by_cases hh : H₁ = 0
    · rw [hh, natDegree_zero]
      decide
    rw [hH₁, natDegree_mul (by intro ht; rw [ht, natDegree_zero] at hs; omega) hh, hs] at hWdeg'
    omega
  refine ⟨H₁, hdeg, ?_⟩
  unfold W at hH₁
  linear_combination -hH₁

end SPR.N7
