import SPR.N7.LastWordZeroConstantFlatWidth
import Mathlib.Order.Interval.Set.Infinite

/-!
# The endpoint derivative of the same flat quadratic width

The exact identity on the physical interval gives an equality of
ordinary polynomials. The second original coefficient then bounds
the derivative of the flat quadratic at the endpoint.
-/

namespace SPR.N7

open Polynomial Set

/-- Clearing the square factor from the true physical ordinary width. -/
noncomputable def zeroConstantFlatPhysicalPolynomial (T w₁ w₂ w₃ : ℝ) : ℝ[X] :=
  C w₁ * (C T - X) ^ 2 + C (w₂ * (T ^ 2 + 4)) * (C T - X) +
    C (w₃ * (T ^ 2 + 4) ^ 2)

/-- The physical and flat expressions represent the same polynomial. -/
theorem zeroConstantFlatWidth_polynomial {h s d μ : ℝ} {W : ℝ[X]}
    (hh : 0 < h) (hs : s ≤ 0) (hd : 0 ≤ d) (hμ : 0 < μ)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h)
      (directPhysicalEndpoint h) d s)
    (hn : W.natDegree ≤ 3) (hw₀ : W.coeff 0 = 0) :
    let T := directPhysicalEndpoint h
    let K := zeroConstantPairScale h s d
    let S := (directPhysicalPair h s d).1
    let D := (directPhysicalPair h s d).2
    zeroConstantFlatWidth S D = C (h ^ 2 / (μ * K ^ 2)) *
      zeroConstantFlatPhysicalPolynomial T (W.coeff 1) (W.coeff 2) (W.coeff 3) := by
  let T := directPhysicalEndpoint h
  let K := zeroConstantPairScale h s d
  let S := (directPhysicalPair h s d).1
  let D := (directPhysicalPair h s d).2
  apply eq_of_infinite_eval_eq
  apply (Set.Iio_infinite T).mono
  intro t ht
  let q := lastWordCayleyCoordinate 0 t
  have hq : 0 < q := lastWordCayleyCoordinate_pos 0 t
  have hq' : q < h⁻¹ := by
    have he : lastWordCayleyFrequency 0 (h⁻¹) = T := by
      simp only [lastWordCayleyFrequency, T, directPhysicalEndpoint, zero_add, inv_inv]
    exact ((lastWordCayleyFrequency_strictMono 0).lt_iff_lt hq (inv_pos.mpr hh)).mp
      (by rw [lastWordCayleyFrequency_coordinate, he]; exact ht)
  have hqt : q - q⁻¹ = t := by
    have he : lastWordCayleyFrequency 0 q = t := lastWordCayleyFrequency_coordinate _ _
    simpa only [lastWordCayleyFrequency, zero_add] using he
  have he := zeroConstantFlatWidth_value hh hs hd hμ hW hn hw₀ hq hq'
  dsimp only at he
  rw [hqt] at he
  change (zeroConstantFlatWidth S D).eval t =
    (C (h ^ 2 / (μ * K ^ 2)) *
      zeroConstantFlatPhysicalPolynomial T (W.coeff 1) (W.coeff 2) (W.coeff 3)).eval t
  simp only [zeroConstantFlatPhysicalPolynomial, eval_mul, eval_C, eval_add, eval_pow,
    eval_sub, eval_X]
  exact he

private theorem zeroConstantFlatWidth_shift_coeff (S D T : ℝ) :
    ((zeroConstantFlatWidth S D).comp (C T + X)).coeff 1 = 2 * D * T + S * (D - 1) := by
  have h :
      (zeroConstantFlatWidth S D).comp (C T + X) =
        C (D * T ^ 2 + S * (D - 1) * T + ((1 + D) ^ 2 - S ^ 2)) +
          C (2 * D * T + S * (D - 1)) * X + C D * X ^ 2 := by
    simp only [zeroConstantFlatWidth, add_comp, mul_comp, C_comp, pow_comp, X_comp,
      map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
    simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, one_comp]
    ring
  rw [h]
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

/-- The actual nonnegative physical quadratic coefficient gives
the monotonicity condition for the same flat width. -/
theorem zeroConstantFlatWidth_endpoint_bound {h s d μ : ℝ} {W : ℝ[X]}
    (hh : 0 < h) (hs : s ≤ 0) (hd : 0 ≤ d) (hμ : 0 < μ)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h)
      (directPhysicalEndpoint h) d s)
    (hn : W.natDegree ≤ 3) (hw₀ : W.coeff 0 = 0) (hw₂ : 0 ≤ W.coeff 2) :
    let T := directPhysicalEndpoint h
    let S := (directPhysicalPair h s d).1
    let D := (directPhysicalPair h s d).2
    2 * D * T ≤ S * (1 - D) := by
  let T := directPhysicalEndpoint h
  let K := zeroConstantPairScale h s d
  let S := (directPhysicalPair h s d).1
  let D := (directPhysicalPair h s d).2
  let P := h ^ 2 / (μ * K ^ 2)
  let Q := zeroConstantFlatPhysicalPolynomial T (W.coeff 1) (W.coeff 2) (W.coeff 3)
  have hK : 0 < K := zeroConstantPairScale_pos hh hs hd
  have hP : 0 < P := div_pos (sq_pos_of_pos hh) (mul_pos hμ (sq_pos_of_pos hK))
  have h := zeroConstantFlatWidth_polynomial hh hs hd hμ hW hn hw₀
  change zeroConstantFlatWidth S D = C P * Q at h
  have hsQ : (Q.comp (C T + X)).coeff 1 = -(W.coeff 2 * (T ^ 2 + 4)) := by
    have hh' : (C T - X).comp (C T + X) = -X := by simp
    have he : Q.comp (C T + X) = C (W.coeff 1) * X ^ 2 -
        C (W.coeff 2 * (T ^ 2 + 4)) * X + C (W.coeff 3 * (T ^ 2 + 4) ^ 2) := by
      unfold Q zeroConstantFlatPhysicalPolynomial
      simp only [add_comp, mul_comp, pow_comp, C_comp, hh']
      ring
    rw [he]
    simp only [coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    norm_num
  have he := congrArg (fun p : ℝ[X] ↦ (p.comp (C T + X)).coeff 1) h
  change ((zeroConstantFlatWidth S D).comp (C T + X)).coeff 1 =
    ((C P * Q).comp (C T + X)).coeff 1 at he
  rw [zeroConstantFlatWidth_shift_coeff, mul_comp, C_comp, coeff_C_mul, hsQ] at he
  have hp := mul_nonneg hP.le (mul_nonneg hw₂ (by positivity : 0 ≤ T ^ 2 + 4))
  change 2 * D * T ≤ S * (1 - D)
  nlinarith only [he, hp]

end SPR.N7
