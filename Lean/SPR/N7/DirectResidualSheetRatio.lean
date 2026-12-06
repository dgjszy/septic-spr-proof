import SPR.N7.DirectResidualRealFactor
import SPR.N7.DirectResidualEarlyWindow

/-!
# Exact contact ratios on both sheets of the same sextic

The positive and reciprocal sheets have the same physical frequency.
At a square contact their values differ by the prescribed signed
monomial factor. The six true Cayley factors inherit that equality.
-/

namespace SPR.N7

open Polynomial

/-- At a contact of the three-factor square the sheet ratio is
positive; at a contact of the two-factor square it is negative. -/
theorem lastWordCayleySextic_contact_ratio {A s a d e f k q : ℝ} (hq : 0 < q)
    (ε : Bool)
    (h : let t := lastWordCayleyFrequency A q
      if ε then (t - s) * (t - a) * (t - f) = 0 else (t - d) * (t - e) = 0) :
    (lastWordCayleySextic A s a d e f k).eval q =
      (if ε then (1 : ℝ) else -1) * q ^ 6 *
        (lastWordCayleySextic A s a d e f k).eval (-q⁻¹) := by
  let t := lastWordCayleyFrequency A q
  have hq' : (-q⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq.ne')
  rw [lastWordCayleySextic_eval _ _ _ _ _ _ _ hq.ne',
    lastWordCayleySextic_eval _ _ _ _ _ _ _ hq', lastWordCayleyFrequency_partner]
  simp only [inv_neg, inv_inv]
  have hP : -(t - s) * (t - a) * (t - f) = -((t - s) * (t - a) * (t - f)) := by ring
  have hD : k * (t - d) * (t - e) = k * ((t - d) * (t - e)) := by ring
  change q ^ 3 * (-(t - s) * (t - a) * (t - f) - k * (t - d) * (t - e) * (q + q⁻¹)) =
    (if ε then (1 : ℝ) else -1) * q ^ 6 *
      ((-q⁻¹) ^ 3 * (-(t - s) * (t - a) * (t - f) - k * (t - d) * (t - e) * (-q⁻¹ + -q)))
  rw [hP, hD]
  cases ε <;> simp only [Bool.true_eq, Bool.false_eq_true, if_true, if_false] at h ⊢
  all_goals
    rw [h]
    field_simp [hq.ne']
    ring

/-- The genuine signed contact product when the same width forces a nonzero denominator. -/
theorem lastWord_factor_ratio_of_den_ne_nonnegative {A s a d e f k u v w r σ δ q : ℝ}
    (hk : 0 < k) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hr : 0 ≤ r)
    (hD : 1 - σ * q + δ * q ^ 2 ≠ 0)
    (hf : lastWordCayleySextic A s a d e f k =
      C (-(1 + k)) * ((X - C u) * (X - C v) * (X - C w)) *
        ((X - C r) * lastWordCayleyQuadratic σ δ))
    (ε : Bool)
    (h : let t := lastWordCayleyFrequency A q
      if ε then (t - s) * (t - a) * (t - f) = 0 else (t - d) * (t - e) = 0) :
    directCayley r q * directCayley u q * ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) *
      (directCayley v q * directCayley w q) = (if ε then (1 : ℝ) else -1) := by
  let E := if ε then (1 : ℝ) else -1
  have he := lastWordCayleySextic_contact_ratio (k := k) hq ε h
  change (lastWordCayleySextic A s a d e f k).eval q = E * q ^ 6 * _ at he
  rw [hf] at he
  simp only [eval_mul, eval_C, eval_sub, eval_X, lastWordCayleyQuadratic, eval_add, eval_pow] at he
  have hwα : -(1 + k) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hval :
      ((q - u) * (q - v) * (q - w)) * ((q - r) * (q ^ 2 + σ * q + δ)) =
        E * ((1 + u * q) * (1 + v * q) * (1 + w * q)) *
          ((1 + r * q) * (1 - σ * q + δ * q ^ 2)) := by
    have hcleared :
        (E * q ^ 6) *
          (((-q⁻¹ - u) * (-q⁻¹ - v) * (-q⁻¹ - w)) *
            ((-q⁻¹ - r) * ((-q⁻¹) ^ 2 + σ * -q⁻¹ + δ))) =
        E * ((1 + u * q) * (1 + v * q) * (1 + w * q)) *
          ((1 + r * q) * (1 - σ * q + δ * q ^ 2)) := by
      field_simp [hq.ne']
      ring
    apply mul_left_cancel₀ hwα
    rw [← hcleared]
    calc
      _ = (E * q ^ 6) * ((-(1 + k)) * ((-q⁻¹ - u) * (-q⁻¹ - v) * (-q⁻¹ - w)) *
          ((-q⁻¹ - r) * ((-q⁻¹) ^ 2 + σ * -q⁻¹ + δ))) := by
        rw [← he]
        ring
      _ = _ := by ring
  have hU : 1 + u * q ≠ 0 := (by positivity : 0 < 1 + u * q).ne'
  have hV : 1 + v * q ≠ 0 := (by positivity : 0 < 1 + v * q).ne'
  have hW : 1 + w * q ≠ 0 := (by positivity : 0 < 1 + w * q).ne'
  have hR : 1 + r * q ≠ 0 := (by positivity : 0 < 1 + r * q).ne'
  change _ = E
  unfold directCayley
  simp only [div_mul_div_comm]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hR hU) hD)
    (mul_ne_zero hV hW))).mpr
  linear_combination hval

/-- The genuine signed contact product when the same width forces a nonzero denominator. -/
theorem lastWord_factor_ratio_of_den_ne {A s a d e f k u v w r σ δ q : ℝ}
    (hk : 0 < k) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (hD : 1 - σ * q + δ * q ^ 2 ≠ 0)
    (hf : lastWordCayleySextic A s a d e f k =
      C (-(1 + k)) * ((X - C u) * (X - C v) * (X - C w)) *
        ((X - C r) * lastWordCayleyQuadratic σ δ))
    (ε : Bool)
    (h : let t := lastWordCayleyFrequency A q
      if ε then (t - s) * (t - a) * (t - f) = 0 else (t - d) * (t - e) = 0) :
    directCayley r q * directCayley u q * ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) *
      (directCayley v q * directCayley w q) = (if ε then (1 : ℝ) else -1) :=
  lastWord_factor_ratio_of_den_ne_nonnegative hk hq hu hv hw hr.le hD hf ε h

/-- The seven genuine frequency positions can now use the exact
signed product of the same six factor readings. -/
theorem directResidual_factor_ratio {A s a d e f k u v w r σ δ q : ℝ}
    (hk : 0 < k) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (hδ : 0 < δ) (hdis : σ ^ 2 < 4 * δ)
    (hf : lastWordCayleySextic A s a d e f k =
      C (-(1 + k)) * ((X - C u) * (X - C v) * (X - C w)) *
        ((X - C r) * lastWordCayleyQuadratic σ δ))
    (ε : Bool)
    (h : let t := lastWordCayleyFrequency A q
      if ε then (t - s) * (t - a) * (t - f) = 0 else (t - d) * (t - e) = 0) :
    directCayley r q * directCayley u q * ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) *
      (directCayley v q * directCayley w q) = (if ε then (1 : ℝ) else -1) :=
  lastWord_factor_ratio_of_den_ne hk hq hu hv hw hr
    (directResidual_early_den_pos hδ hdis q).ne' hf ε h

end SPR.N7
