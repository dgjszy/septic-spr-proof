import SPR.N7.LastWordFlatLateCompanion
import SPR.N7.LastWordZeroConstantFlatSpectrum
import SPR.N7.OriginLastFilledLateFactors

/-!
# The true last cubic sign after freezing the earlier residual

The monotone affine tilt can be frozen at the first late contact.
The positive scale of the same two early poles then transports the
last cubic's nonpositive value exactly.
-/

namespace SPR.N7

/-- Freezing the lower tilt cannot increase the true last cubic value. -/
theorem lastWord_flat_filled_cubic_nonpos {u v w d f S D : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hD : 0 ≤ D)
    (hNd : u + v < d) (hdz : d < w - w⁻¹) (hzf : w - w⁻¹ < f)
    (hP : (zeroConstantFlatSpectra u v w S D).2.eval f = 0) :
    let g := directResidualG (-S) D 0 d
    directFlatP₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) f -
      g * directFlatC₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) f ≤ 0 := by
  have hP' := (zeroConstantFlatSpectra_eval (u := u) (v := v) (w := w)
    (S := S) (t := f) hD).2
  rw [hP] at hP'
  change 0 = _ - directResidualG (-S) D 0 f *
    directFlatC₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) f at hP'
  have hC := lastWord_flat_cubic_companion_pos hu hv hw (hNd.trans hdz) hzf.le
  have hθ := zeroConstant_flat_tilt_antitone (S := S) hD (hdz.trans hzf).le
  have h := mul_le_mul_of_nonneg_right hθ hC.le
  linarith only [hP', h]

/-- Under the common positive scale the coefficients of the filled
cubic have the exact normalization of the terminal sign statement. -/
theorem lastWord_flat_scaled_filled_cubic {u v w f g : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hP : directFlatP₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) f -
      g * directFlatC₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) f ≤ 0) :
    let l := √(1 + u * v)
    originLastFilledP (1 + u * v)⁻¹ ((u + v) / l) (w / l) (g / l) (f / l) ≤ 0 := by
  let l := √(1 + u * v)
  let h := (1 + u * v)⁻¹
  let A := directFlatP₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) f -
    g * directFlatC₀ (u + v + w) (u * v + v * w + u * w) (u * v * w) f
  let B := originLastFilledP h ((u + v) / l) (w / l) (g / l) (f / l)
  have hp : 0 < 1 + u * v := by positivity
  have hl : 0 < l := Real.sqrt_pos.mpr hp
  have hl₂ : l ^ 2 = 1 + u * v := Real.sq_sqrt hp.le
  let R := directFlatR (u + v + w) (u * v * w) f
  let D := directFlatD₀ (u + v + w) (u * v + v * w + u * w) f
  have hh : 0 < h := inv_pos.mpr hp
  have heh : h = (l ^ 2)⁻¹ := by unfold h; rw [hl₂]
  have hr : (u + v) / l + (w / l) / h - f / l = R / l := by
    unfold R directFlatR h
    rw [div_inv_eq_mul]
    ring
  have hd : (f / l) ^ 2 - ((u + v) / l + w / l) * (f / l) +
      (1 + ((u + v) / l) * (w / l)) = D / l ^ 2 := by
    unfold D directFlatD₀
    field_simp [hl.ne']
    linear_combination hl₂
  have he : B * l ^ 3 = A := by
    unfold B originLastFilledP
    dsimp only
    rw [hr, hd, heh]
    unfold A directFlatP₀ directFlatC₀
    change (-(f / l * (D / l ^ 2)) + 2 * (l ^ 2)⁻¹ * (R / l) -
      g / l * (f / l * (R / l) + 2 * (D / l ^ 2))) * l ^ 3 =
      -f * D + 2 * R - g * (f * R + 2 * D)
    field_simp [hl.ne'] <;> ring
  change A ≤ 0 at hP
  change B ≤ 0
  exact nonpos_of_mul_nonpos_left (he.symm ▸ hP) (by positivity)

end SPR.N7
