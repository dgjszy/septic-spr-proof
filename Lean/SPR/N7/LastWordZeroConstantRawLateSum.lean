import SPR.N7.LastWordZeroConstantFlatSpectrum

/-!
# The actual cubic sum on the unscaled flat chart

The coefficient of degree two keeps the actual affine tilt. The
same five-root factorization then bounds the last contact using
the ordinary early angular margins and the true residual pair.
-/

namespace SPR.N7

open Polynomial

/-- The coefficient identity for the three actual flat cubic roots. -/
theorem zeroConstant_flat_last_root_sum {u v w S D d s a f : ℝ}
    (hD : 0 ≤ D)
    (hP : (zeroConstantFlatSpectra u v w S D).2 =
      C (-(1 + D)⁻¹) * ((X - C s) * (X - C a) * (X - C f))) :
    let g := directResidualG (-S) D 0 d
    s + a + f = u + v + w - g + D * (u * v * w - g - d) := by
  let g := directResidualG (-S) D 0 d
  let G := S / (1 + D)
  let ε := D / (1 + D)
  let ρ := (1 + D)⁻¹
  let A := u + v + w + u * v * w
  let B := u + v + w
  let C₀ := 1 + u * v + v * w + u * w
  let P := (zeroConstantFlatSpectra u v w S D).2
  have hp : 0 < 1 + D := add_pos_of_pos_of_nonneg zero_lt_one hD
  have hpoly : P = C (-1 + ε) * X ^ 3 + C (B - G + ε * (A - 2 * B)) * X ^ 2 +
      C (-C₀ - 2 - G * (A - 2 * B) + ε * (2 * C₀)) * X + C (2 * A - G * (2 * C₀)) := by
    unfold P zeroConstantFlatSpectra zeroConstantTilt G ε A B C₀
    simp only [map_add, map_sub, map_neg, map_mul, map_one, map_ofNat]
    ring
  have hcoef : P.coeff 2 = B - G + ε * (A - 2 * B) := by
    rw [hpoly]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hroots : ((X - C s) * (X - C a) * (X - C f) : ℝ[X]) =
      X ^ 3 - C (s + a + f) * X ^ 2 + C (s * a + s * f + a * f) * X - C (s * a * f) := by
    simp only [map_add, map_mul]
    ring
  have hsum : P.coeff 2 = ρ * (s + a + f) := by
    rw [show P = _ from hP, hroots]
    simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    norm_num only [show (2 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide,
      show (2 : ℕ) ≠ 0 by decide, if_false, if_true, mul_zero, sub_zero, zero_add]
    unfold ρ
    ring
  have hG : G = g + ε * d := by
    unfold G ε g directResidualG directResidualJ
    field_simp [hp.ne'] <;> ring
  rw [hsum, hG] at hcoef
  have hr : 0 < ρ := inv_pos.mpr hp
  apply (mul_right_inj' hr.ne').mp
  have hρε : 1 - ρ - ε = 0 := by
    unfold ρ ε
    field_simp [hp.ne'] <;> ring
  have hε : ε = ρ * D := by unfold ε ρ; rw [div_eq_mul_inv, mul_comm]
  change ρ * (s + a + f) = ρ * (B - g + D * (u * v * w - g - d))
  have hA : A - 2 * B = u * v * w - B := by unfold A B; ring
  rw [hA] at hcoef
  linear_combination hcoef + (B - g) * hρε + (u * v * w - g - d) * hε

/-- The ordinary flat width bound and both genuine early angles
control the actual last contact by the same pole sum. -/
theorem zeroConstant_flat_last_root_lt {u v w D g d s a f : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hD : 0 ≤ D)
    (hSmall : D ≤ (w ^ 2)⁻¹) (hg : 0 ≤ g) (hd : 0 < d)
    (hs : 2 * u < s) (ha : 2 * u < a)
    (hSum : s + a + f = u + v + w - g + D * (u * v * w - g - d)) :
    f < u + v + w + u * v / w - 4 * u := by
  have hCut : D * (u * v * w - g - d) ≤ u * v / w := by
    calc
      _ ≤ D * (u * v * w) := mul_le_mul_of_nonneg_left (by linarith only [hg, hd]) hD
      _ ≤ (w ^ 2)⁻¹ * (u * v * w) := mul_le_mul_of_nonneg_right hSmall (by positivity)
      _ = _ := by field_simp [hw.ne'] <;> ring
  linarith only [hs, ha, hg, hSum, hCut]

end SPR.N7
