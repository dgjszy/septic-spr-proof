import SPR.N7.DirectResidualMonotonicity

/-!
# A bound on the actual first late squared contact

Freeze the common residual function at the first late contact.
The resulting quadratic contains that contact and has a second root
strictly beyond the actual second late contact. Its value at the sum
of the first two pole parameters gives the strict distance bound.
-/

namespace SPR.N7

/-- The fixed quadratic at a single common residual reading. -/
noncomputable def directFilledQuadratic (u v w g t : ℝ) : ℝ :=
  (t - (u + v)) * (t - w + g) + (1 + u * v) * (1 - w * g)

/-- The difference between two readings is proportional to one signed affine factor. -/
theorem directFilledQuadratic_difference (u v w g g' t : ℝ) :
    directFilledQuadratic u v w g t - directFilledQuadratic u v w g' t =
      -(g - g') * (u + v + w + u * v * w - t) := by
  unfold directFilledQuadratic
  ring

/-- Freezing the decreasing residual makes the exact second late readout negative. -/
theorem directFilledQuadratic_next_neg {u v w d e γ₁ γ₂ : ℝ}
    (horder : γ₂ < γ₁) (hR : e < u + v + w + u * v * w)
    (he : directFilledQuadratic u v w γ₂ e = 0) :
    directFilledQuadratic u v w γ₁ e < 0 := by
  obtain h := directFilledQuadratic_difference u v w γ₁ γ₂ e
  rw [he, sub_zero, neg_mul] at h
  rw [h]
  exact neg_neg_of_pos (mul_pos (sub_pos.mpr horder) (sub_pos.mpr hR))

/-- The fixed quadratic has a genuinely larger second root and the
actual first late contact is strictly within the required distance. -/
theorem directFilledQuadratic_root_bound {u v w g d e : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hg : 0 < g)
    (hNd : u + v < d) (hde : d < e)
    (hd : directFilledQuadratic u v w g d = 0)
    (he : directFilledQuadratic u v w g e < 0) :
    let e' := u + v + w - g - d
    e < e' ∧ (d - (u + v)) ^ 2 < (1 + u * v) * (1 - w * g) ∧
      0 < 1 - w * g ∧ 1 - w * g < 1 := by
  let e' := u + v + w - g - d
  have hfactor (t : ℝ) :
      directFilledQuadratic u v w g t = (t - d) * (t - e') := by
    unfold directFilledQuadratic e' at *
    linear_combination hd
  have h' : e < e' := by
    rw [hfactor] at he
    exact sub_neg.mp (neg_of_mul_neg_right he (sub_nonneg.mpr hde.le))
  have hN : (1 + u * v) * (1 - w * g) =
      (d - (u + v)) * (e' - (u + v)) := by
    have h := hfactor (u + v)
    unfold directFilledQuadratic at h
    linear_combination h
  have hdist : (d - (u + v)) ^ 2 < (1 + u * v) * (1 - w * g) := by
    rw [hN, pow_two]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hde.trans h') _) (sub_pos.mpr hNd)
  have hpos : 0 < 1 - w * g :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt hdist)
      (add_nonneg zero_le_one (mul_nonneg hu.le hv.le))
  exact ⟨h', hdist, hpos, sub_lt_self _ (mul_pos hw hg)⟩

/-- Removing the first-root equation gives the exact normalized last-pole gap. -/
theorem directFilledQuadratic_late_gap {N H m h w : ℝ}
    (hH : 0 < H) (hmH : H ^ 2 < m) (hm₁ : m < 1)
    (hh : 0 < h) (hh₁ : h < 1) (hw : 0 < w) (hN : 0 ≤ N)
    (heq : w = N + H + m / H + h * (1 - m) / w) :
    let U := N + 2 * H
    U < w ∧ H * (1 - h * H / U) <
      (m / H) * (1 - h * H / w) := by
  let U := N + 2 * H
  have hU : 0 < U := add_pos_of_nonneg_of_pos hN (mul_pos (by norm_num) hH)
  have hm : H < m / H := (lt_div_iff₀ hH).mpr (by simpa [pow_two] using hmH)
  have hUw : U < w := by
    have haux := div_pos (mul_pos hh (sub_pos.mpr hm₁)) hw
    unfold U
    linarith only [heq, hm, haux]
  refine ⟨hUw, ?_⟩
  have hratio := div_lt_div_of_pos_left (mul_pos hh hH) hU hUw
  have hhU : h * H / U < 1 := by
    apply (div_lt_one hU).mpr
    have hlt := mul_lt_mul_of_pos_right hh₁ hH
    unfold U
    linarith only [hlt, hH, hN]
  exact mul_lt_mul hm (sub_le_sub_left hratio.le 1)
    (sub_pos.mpr hhU) (div_nonneg ((sq_nonneg H).trans hmH.le) hH.le)

end SPR.N7
