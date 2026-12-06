import SPR.N7.DirectResidualWidthRecovery

/-!
# Recovering the ordinary width at unit lower gain

The three fixed reference roots cancel the same physical width
factor. Here the extra sheet root is zero, so its paired product
is the constant minus one for every actual positive parameter.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The exact ordinary polynomial of the unit gain residual width. -/
noncomputable def directUnitWidthShape (A D S : ℝ) : ℝ[X] :=
  C D * (X - C A) ^ 2 + C (S * (D - 1)) * (X - C A) + C ((1 + D) ^ 2 - S ^ 2)

set_option maxHeartbeats 2000000 in
-- Normalize the two complete products of the six sheet factors.
/-- The same ordinary width is a positive multiple of the paired quadratic. -/
theorem directUnit_recover_width {A s a d e f u v w D S : ℝ} {W : ℝ[X]}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hF : lastWordCayleySextic A s a d e f 1 =
      C (-2) * ((X - C u) * (X - C v) * (X - C w)) *
        (X * lastWordCayleyQuadratic S D))
    (hS : ∀ t : ℝ,
      ((t - s) * (t - a) * (t - f)) ^ 2 -
          ((t - d) * (t - e)) ^ 2 * ((t - A) ^ 2 + 4) =
        (lastWordCayleyFrequency A u - t) * (lastWordCayleyFrequency A v - t) *
          (lastWordCayleyFrequency A w - t) * W.eval t) :
    W = C (4 * u * v * w) * directUnitWidthShape A D S := by
  let p₁ := lastWordCayleyFrequency A u
  let p₂ := lastWordCayleyFrequency A v
  let p₃ := lastWordCayleyFrequency A w
  let B := sourceTriple p₁ p₂ p₃
  have hB : B ≠ 0 := by
    have h := sourceTriple_lc p₁ p₂ p₃
    change B.leadingCoeff = -1 at h
    intro hzero
    rw [hzero, leadingCoeff_zero] at h
    exact (by norm_num : (0 : ℝ) ≠ -1) h
  apply mul_left_cancel₀ hB
  apply Polynomial.funext
  intro t
  let q := lastWordCayleyCoordinate A t
  have hq : 0 < q := lastWordCayleyCoordinate_pos A t
  have hT : lastWordCayleyFrequency A q = t := lastWordCayleyFrequency_coordinate A t
  have hFval (x : ℝ) :
      (lastWordCayleySextic A s a d e f 1).eval x =
        -2 * ((x - u) * (x - v) * (x - w)) * (x * (x ^ 2 + S * x + D)) := by
    rw [hF]
    simp only [lastWordCayleyQuadratic, eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X]
  have hpA (a : ℝ) (ha : a ≠ 0) :
      (q - a) * (-q⁻¹ - a) = a * (lastWordCayleyFrequency A a - t) := by
    rw [lastWordCayley_linear_pair (q := q) hq.ne' ha, ← hT]
    unfold lastWordCayleyFrequency
    ring
  have hqT : q - q⁻¹ = t - A := by unfold lastWordCayleyFrequency at hT; linarith only [hT]
  have hQ := lastWordCayley_quadratic_pair hq.ne' S D
  rw [hqT] at hQ
  have hpair := lastWordCayleySextic_partner_product (A := A) (s := s) (a := a)
    (d := d) (e := e) (f := f) (k := 1) hq.ne'
  dsimp only at hpair
  rw [hT, hFval, hFval] at hpair
  simp only [one_pow, one_mul] at hpair
  rw [hS] at hpair
  have hpair' :
      (-2 * ((q - u) * (q - v) * (q - w)) * (q * (q ^ 2 + S * q + D))) *
        (-2 * ((-q⁻¹ - u) * (-q⁻¹ - v) * (-q⁻¹ - w)) *
          (-q⁻¹ * ((-q⁻¹) ^ 2 + S * (-q⁻¹) + D))) =
      -4 * ((q - u) * (-q⁻¹ - u)) * ((q - v) * (-q⁻¹ - v)) * ((q - w) * (-q⁻¹ - w)) *
        ((q ^ 2 + S * q + D) * ((-q⁻¹) ^ 2 + S * (-q⁻¹) + D)) := by
    calc
      _ = 4 * (q * -q⁻¹) * ((q - u) * (-q⁻¹ - u)) * ((q - v) * (-q⁻¹ - v)) *
          ((q - w) * (-q⁻¹ - w)) *
            ((q ^ 2 + S * q + D) * ((-q⁻¹) ^ 2 + S * (-q⁻¹) + D)) := by ring
      _ = _ := by rw [mul_neg, mul_inv_cancel₀ hq.ne']; ring
  rw [hpair', hpA u hu.ne', hpA v hv.ne', hpA w hw.ne', hQ] at hpair
  simp only [B, p₁, p₂, p₃, eval_mul, eval_C, sourceTriple_eval, directUnitWidthShape,
    eval_add, eval_X, eval_sub, eval_pow]
  linear_combination hpair

/-- The two relevant top coefficients of the residual width are read
after the same shift of the rest of the spectrum. -/
theorem directUnitWidthShape_coeff (A D S : ℝ) :
    (directUnitWidthShape A D S).coeff 2 = D ∧
      (directUnitWidthShape A D S).coeff 1 = S * (D - 1) - 2 * D * A := by
  have he : directUnitWidthShape A D S = C D * X ^ 2 + C (S * (D - 1) - 2 * D * A) * X +
      C (D * A ^ 2 - S * (D - 1) * A + ((1 + D) ^ 2 - S ^ 2)) := by
    unfold directUnitWidthShape
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  rw [he]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

end SPR.N7
