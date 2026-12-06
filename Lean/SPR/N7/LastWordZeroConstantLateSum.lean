import SPR.N7.OriginLastClosedParameterRegion

/-!
# The next coefficient of the actual flat late cubic

The actual affine tilt and the same three contact positions give
a strict upper bound on the last contact. The upper height
comparison then bounds the original first pole proportion.
-/

namespace SPR.N7

open Polynomial

/-- The actual cubic with the residual affine slope retained. -/
noncomputable def zeroConstantScaledCubic (h N w g ε d : ℝ) : ℝ[X] :=
  let R := C (N + w / h) - X
  let D := X ^ 2 - C (N + w) * X + C (1 + N * w)
  (-(X * D) + C (2 * h) * R - (C (g + ε * d) - C ε * X) * (X * R + C 2 * D))

/-- The actual sum of the three contacts under the same affine tilt. -/
theorem zeroConstantScaledCubic_root_sum {h c N w g ε d s a f : ℝ}
    (hh : 0 < h) (hch : c + h = 1) (hε : ε < 1)
    (hP : zeroConstantScaledCubic h N w g ε d =
      C (-(1 - ε)) * ((X - C s) * (X - C a) * (X - C f))) :
    s + a + f = N + (w - g) + ε / (1 - ε) * (c / h * w - g - d) := by
  let A := N + w / h
  let B := N + w
  let C₀ := 1 + N * w
  have hshape :
      zeroConstantScaledCubic h N w g ε d =
        C (-1 + ε) * X ^ 3 + C (B - (g + ε * d) + ε * (A - 2 * B)) * X ^ 2 +
          C (-C₀ - 2 * h - (g + ε * d) * (A - 2 * B) + ε * (2 * C₀)) * X +
            C (2 * h * A - (g + ε * d) * (2 * C₀)) := by
    unfold zeroConstantScaledCubic A B C₀
    simp only [map_add, map_sub, map_neg, map_mul, map_one, map_ofNat]
    ring
  have hcoef := congrArg (fun F : ℝ[X] ↦ F.coeff 2) hP
  dsimp only at hcoef
  have hprod : (X - C s) * (X - C a) * (X - C f) =
      X ^ 3 - C (s + a + f) * X ^ 2 + C (s * a + s * f + a * f) * X - C (s * a * f) := by
    simp only [map_add, map_mul]
    ring
  rw [hshape, hprod] at hcoef
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at hcoef
  norm_num at hcoef
  unfold A B at hcoef
  field_simp [hh.ne', (sub_pos.mpr hε).ne']
  field_simp [hh.ne'] at hcoef
  linear_combination -hcoef - (ε * w) * hch

/-- A small affine residual coefficient and the two genuine early
angular margins give the advertised upper bound for the last contact. -/
theorem zeroConstant_last_contact_bound {h c k N w g ε d s a f : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hw : 0 < w)
    (hg : 0 ≤ g) (hd : 0 < d) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hSmall : ε / (1 - ε) ≤ h / w ^ 2)
    (hs : 2 * c * k < s) (ha : 2 * c * k < a)
    (hSum : s + a + f = N + (w - g) + ε / (1 - ε) * (c / h * w - g - d)) :
    f < N + w + c / w - 4 * c * k := by
  have hε₀ : 0 ≤ ε / (1 - ε) := div_nonneg hε (sub_nonneg.mpr hε₁.le)
  have hcut : ε / (1 - ε) * (c / h * w - g - d) ≤ c / w := by
    have ha : c / h * w - g - d ≤ c / h * w := by linarith only [hg, hd]
    calc
      _ ≤ ε / (1 - ε) * (c / h * w) := mul_le_mul_of_nonneg_left ha hε₀
      _ ≤ h / w ^ 2 * (c / h * w) := mul_le_mul_of_nonneg_right hSmall
        (mul_pos (div_pos hc hh) hw).le
      _ = _ := by field_simp [hw.ne', hh.ne'] <;> ring
  linarith only [hs, ha, hSum, hcut, hg]

/-- The same terminal sum and the actual upper height constrain the
first pole proportion on the true long late branch. -/
theorem zeroConstant_c_lt_three_quarters_of_tail {h c k N w M f : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hch : h = 1 - c) (hk : 0 < k)
    (hwv : k⁻¹ < w) (hNw : N < w)
    (hM : 2 * M = w / h + (c - h) * N / c - h / (c * w))
    (hMf : M < f) (hf : f < N + w + c / w - 4 * c * k) :
    c < 3 / 4 := by
  have hv := inv_pos.mpr hk
  have hw := hv.trans hwv
  have hcost :
      c * (2 * c - 1) * w <
        h * N + h * (h + 2 * c ^ 2) / w - 8 * c ^ 2 * h / k⁻¹ := by
    have hs := mul_lt_mul_of_pos_right (hMf.trans hf) (show 0 < 2 * c * h by positivity)
    have he : M * (2 * c * h) = c * w + h * (c - h) * N - h ^ 2 / w := by
      rw [show M * (2 * c * h) = 2 * M * (c * h) by ring, hM]
      field_simp [hh.ne', hc.ne', hw.ne'] <;> ring
    rw [he] at hs
    rw [div_inv_eq_mul]
    have hcw : c * w - 2 * c * h * w = c * (2 * c - 1) * w := by rw [hch]; ring
    have hN : 2 * c * h * N - h * (c - h) * N = h * N := by rw [hch]; ring
    have hfrac : h * (h + 2 * c ^ 2) / w = h ^ 2 / w + 2 * c ^ 2 * h / w := by ring
    rw [hfrac]
    ring_nf at hs hcw hN ⊢
    linarith only [hs, hcw, hN]
  exact originLast_c_lt_three_quarters hc.le hh hch hv hwv hNw hcost

end SPR.N7
