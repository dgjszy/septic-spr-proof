import SPR.N7.LastWordCayleyLift
import SPR.N7.DirectResidualJointFactors
import SPR.N7.DirectResidualEarlyWindow

/-!
# Moving the same ordinary origin to the end of the flat chart

The Cayley change sends the physical origin to the end of the
frequency interval. The physical frequency is a positive constant
divided by the distance to this endpoint. The two transformed
residual factors are read with the original normalization.
-/

namespace SPR.N7

/-- The original positive sheet parameter recovered from the flat one. -/
noncomputable def directPhysicalParameter (h q : ℝ) : ℝ := (q + h) / (1 - h * q)

/-- The actual endpoint in the relative real frequency. -/
noncomputable def directPhysicalEndpoint (h : ℝ) : ℝ := h⁻¹ - h

/-- The two denominators are exactly the same distance factor. -/
theorem directPhysical_denominator {h q : ℝ} (hh : 0 < h) (hq : 0 < q) :
    (q + h) * (1 - h * q) =
      h * q * (directPhysicalEndpoint h - (q - q⁻¹)) := by
  unfold directPhysicalEndpoint
  field_simp [hh.ne', hq.ne']
  ring

/-- The physical frequency is the reciprocal distance after the
common Cayley change. -/
theorem directPhysical_frequency {h q : ℝ} (hh : 0 < h) (hq : 0 < q) (hq' : q < h⁻¹) :
    lastWordCayleyFrequency (directPhysicalEndpoint h) (directPhysicalParameter h q) =
      ((directPhysicalEndpoint h) ^ 2 + 4) / (directPhysicalEndpoint h - (q - q⁻¹)) := by
  have hs : 0 < 1 - h * q := sub_pos.mpr (by
    simpa only [mul_inv_cancel₀ hh.ne'] using mul_lt_mul_of_pos_left hq' hh)
  have hsum := add_pos hq hh
  have hdist : 0 < directPhysicalEndpoint h - (q - q⁻¹) := by
    have hp := mul_pos hsum hs
    rw [directPhysical_denominator hh hq] at hp
    exact pos_of_mul_pos_right hp (mul_nonneg hh.le hq.le)
  unfold lastWordCayleyFrequency directPhysicalParameter
  rw [show (directPhysicalEndpoint h - (q - q⁻¹)) =
    (q + h) * (1 - h * q) / (h * q) from
    (eq_div_iff (mul_pos hh hq).ne').mpr (by rw [mul_comm, ← directPhysical_denominator hh hq])]
  unfold directPhysicalEndpoint
  rw [inv_div]
  field_simp [hs.ne', hsum.ne', hh.ne', hq.ne']
  ring

/-- Transform the actual negative real sheet root without changing
its physical branch. -/
noncomputable def directPhysicalRoot (h r : ℝ) : ℝ := (h - r) / (1 + r * h)

/-- The two coefficients of the transformed monic conjugate pair. -/
noncomputable def directPhysicalPair (h s d : ℝ) : ℝ × ℝ :=
  ((2 * h + s * (1 - h ^ 2) - 2 * d * h) / (1 - s * h + d * h ^ 2),
    (h ^ 2 + s * h + d) / (1 - s * h + d * h ^ 2))

/-- The transformed real root lies strictly between the negative
of the physical endpoint parameter and zero. -/
theorem directPhysicalRoot_bounds {h r : ℝ} (hr : 0 < r) (hrh : r < h) :
    0 < directPhysicalRoot h r ∧ directPhysicalRoot h r < h := by
  have hh := hr.trans hrh
  have hd : 0 < 1 + r * h := by positivity
  refine ⟨div_pos (sub_pos.mpr hrh) hd, (div_lt_iff₀ hd).mpr ?_⟩
  nlinarith only [mul_pos hr (add_pos zero_lt_one (sq_pos_of_pos hh))]

/-- Transforming the conjugate pair preserves its nonreal root
condition and positive constant. -/
theorem directPhysicalPair_discriminant {h s d : ℝ} (hh : 0 < h)
    (hd : 0 < d) (hds : s ^ 2 < 4 * d) :
    0 < (directPhysicalPair h s d).2 ∧
      (directPhysicalPair h s d).1 ^ 2 < 4 * (directPhysicalPair h s d).2 := by
  have hp : 0 < h ^ 2 + s * h + d := by nlinarith only [hds, sq_nonneg (2 * h + s)]
  have hDen := directResidual_early_den_pos hd hds h
  refine ⟨div_pos hp hDen, ?_⟩
  unfold directPhysicalPair
  dsimp only
  rw [div_pow]
  have hsign := mul_pos (sq_pos_of_pos (add_pos zero_lt_one (sq_pos_of_pos hh))) (sub_pos.mpr hds)
  apply (div_lt_iff₀ (sq_pos_of_pos hDen)).mpr
  have hc : 4 * ((h ^ 2 + s * h + d) / (1 - s * h + d * h ^ 2)) *
      (1 - s * h + d * h ^ 2) ^ 2 = 4 * (h ^ 2 + s * h + d) * (1 - s * h + d * h ^ 2) := by
    field_simp [hDen.ne']
  rw [hc]
  nlinarith only [hsign]

/-- The same three factors have these elementary symmetric sums
in the flat chart. -/
noncomputable def directPhysicalSymmetric (h r s d : ℝ) : ℝ × ℝ × ℝ :=
  let a := directPhysicalRoot h r
  let Q := directPhysicalPair h s d
  (-a - Q.1, a * Q.1 + Q.2, -a * Q.2)

/-- The flat numerator and denominator are positive up to and including
the point where the original positive sheet tends to infinity. -/
theorem directPhysical_products_pos {h r s d q : ℝ}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d)
    (hq : 0 < q) (hq' : q ≤ h⁻¹) :
    let R := directPhysicalSymmetric h r s d
    0 < directResidualU R.1 R.2.1 R.2.2 q ∧
      0 < directResidualV R.1 R.2.1 R.2.2 q := by
  let a := directPhysicalRoot h r
  let Q := directPhysicalPair h s d
  have hh := hr.trans hrh
  have ⟨ha, hah⟩ := directPhysicalRoot_bounds hr hrh
  have ⟨hQ, hDisc⟩ := directPhysicalPair_discriminant hh hd hds
  have hQ₁ : 0 < q ^ 2 + Q.1 * q + Q.2 := by nlinarith only [hDisc, sq_nonneg (2 * q + Q.1)]
  have hQ₂ := directResidual_early_den_pos hQ hDisc q
  have hhq : h * q ≤ 1 := by
    simpa only [mul_inv_cancel₀ hh.ne'] using mul_le_mul_of_nonneg_left hq' hh.le
  have ha₁ : 0 < 1 - a * q :=
    sub_pos.mpr ((mul_lt_mul_of_pos_right hah hq).trans_le hhq)
  have h₁ := mul_pos (add_pos hq ha) hQ₁
  have h₂ := mul_pos ha₁ hQ₂
  unfold directPhysicalSymmetric directResidualU directResidualV
  constructor
  · change 0 < q ^ 3 - (-a - Q.1) * q ^ 2 + (a * Q.1 + Q.2) * q - -a * Q.2
    nlinarith only [h₁]
  · change 0 < 1 + (-a - Q.1) * q + (a * Q.1 + Q.2) * q ^ 2 + -a * Q.2 * q ^ 3
    nlinarith only [h₂]

end SPR.N7
