import SPR.N7.DirectPhysicalChartAlgebra
import SPR.N7.LastWordZeroConstantFlatWidthEndpoint

/-!
# The same late equations after the decreasing residual is frozen

The affine companion to the late quadratic is positive before
the actual last reference pole. The companion to the cubic is
positive after the last pole in the long late branch. Both
inequalities also hold at a zero ordinary residual slope.
-/

namespace SPR.N7

/-- The actual affine residual is nonnegative up to the physical
cutoff, even when its leading ordinary coefficient vanishes. -/
theorem zeroConstant_flat_tilt_nonneg {S D T t : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hT : 0 < T) (ht : t ≤ T) (hWidth : 2 * D * T ≤ S * (1 - D)) :
    0 ≤ directResidualG (-S) D 0 t := by
  have hden : 0 < 1 + D := by positivity
  have he : directResidualG (-S) D 0 t = (S - D * t) / (1 + D) := by
    unfold directResidualG directResidualJ
    field_simp [hden.ne'] <;> ring
  rw [he]
  apply div_nonneg _ hden.le
  have h₁ := mul_le_mul_of_nonneg_left ht hD
  have h₂ := mul_nonneg hS hD
  have h₃ := mul_nonneg hD hT.le
  nlinarith only [hWidth, h₁, h₂, h₃]

/-- The actual affine residual is nonincreasing on the whole flat line. -/
theorem zeroConstant_flat_tilt_antitone {S D : ℝ} (hD : 0 ≤ D) :
    Antitone (directResidualG (-S) D 0) := by
  have hden : 0 < 1 + D := by positivity
  have he (t : ℝ) : directResidualG (-S) D 0 t = (S - D * t) / (1 + D) := by
    unfold directResidualG directResidualJ
    field_simp [hden.ne'] <;> ring
  intro a b hab
  rw [he, he]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hab hD) _) hden.le

/-- Freezing the same nonincreasing residual after the first late
root gives a nonpositive readout at the true second root. -/
theorem lastWord_filled_quadratic_nonpos {u v w d e gd ge : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hew : e < w - w⁻¹) (hg : ge ≤ gd) (he : directFilledQuadratic u v w ge e = 0) :
    directFilledQuadratic u v w gd e ≤ 0 := by
  have hR : 0 < u + v + w + u * v * w - e := by
    have hw' := inv_pos.mpr hw
    linarith only [hew, hu, hv, hw', mul_pos (mul_pos hu hv) hw]
  have hh := directFilledQuadratic_difference u v w gd ge e
  rw [he, sub_zero, neg_mul] at hh
  rw [hh]
  exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hg) hR.le)

/-- The first late root is separated from the larger filled root
even when freezing the residual keeps the second contact fixed. -/
theorem lastWord_filled_quadratic_offsets {u v w g d e : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hg : 0 ≤ g)
    (hNd : u + v < d) (hde : d < e)
    (hd : directFilledQuadratic u v w g d = 0)
    (he : directFilledQuadratic u v w g e ≤ 0) :
    let e' := u + v + w - g - d
    e ≤ e' ∧ (d - (u + v)) ^ 2 < (1 + u * v) * (1 - w * g) ∧
      0 < 1 - w * g ∧ 1 - w * g ≤ 1 := by
  let e' := u + v + w - g - d
  have hfactor (t : ℝ) :
      directFilledQuadratic u v w g t = (t - d) * (t - e') := by
    unfold directFilledQuadratic e' at *
    linear_combination hd
  have h' : e ≤ e' := by
    rw [hfactor] at he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (sub_pos.mpr hde))
  have hN : (1 + u * v) * (1 - w * g) =
      (d - (u + v)) * (e' - (u + v)) := by
    have h := hfactor (u + v)
    unfold directFilledQuadratic at h
    linear_combination h
  have hdist : (d - (u + v)) ^ 2 < (1 + u * v) * (1 - w * g) := by
    rw [hN, pow_two]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hde.trans_le h') _) (sub_pos.mpr hNd)
  have hpos : 0 < 1 - w * g :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt hdist)
      (add_nonneg zero_le_one (mul_nonneg hu.le hv.le))
  exact ⟨h', hdist, hpos, sub_le_self _ (mul_nonneg hw.le hg)⟩

/-- The cubic companion is positive at and after the last
reference pole in the branch with the first late contact beyond the sum. -/
theorem lastWord_flat_cubic_companion_pos {u v w t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hN : u + v < w - w⁻¹) (ht : w - w⁻¹ ≤ t) :
    0 < directFlatC₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) t := by
  have hT : 0 < t := (add_pos hu hv).trans (hN.trans_le ht)
  have hwN : u + v < w := (hN.trans_le (sub_le_self _ (inv_nonneg.mpr hw.le)))
  have hshape :
      directFlatC₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) t =
        t * (t - (u + v) - w) + (u * v * w) * t + 2 * (1 + u * v + v * w + u * w) := by
    unfold directFlatC₀ directFlatR directFlatD₀
    ring
  rw [hshape]
  have hp := mul_nonneg (mul_nonneg (mul_nonneg hu.le hv.le) hw.le) hT.le
  by_cases h₂ : 2 * w ≤ t
  · have h₁ := mul_nonneg hT.le (show 0 ≤ t - (u + v) - w by linarith only [hwN, h₂])
    nlinarith only [h₁, hp, mul_nonneg hu.le hv.le, mul_nonneg hv.le hw.le, mul_nonneg hu.le hw.le]
  have h₂' : t ≤ 2 * w := (lt_of_not_ge h₂).le
  have hn := mul_nonneg (add_pos hu hv).le (sub_nonneg.mpr h₂')
  have htw : -1 ≤ t * (t - w) := by
    by_cases hwt : w ≤ t
    · have h := mul_nonneg hT.le (sub_nonneg.mpr hwt)
      linarith only [h]
    · have hh : w - t ≤ w⁻¹ := by linarith only [ht]
      have he := mul_le_mul (lt_of_not_ge hwt).le hh (sub_nonneg.mpr (lt_of_not_ge hwt).le) hw.le
      rw [mul_inv_cancel₀ hw.ne'] at he
      linarith only [he]
  nlinarith only [hn, htw, hp, mul_nonneg hu.le hv.le]

end SPR.N7
