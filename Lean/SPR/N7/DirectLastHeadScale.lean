import SPR.N7.DirectPhysicalOriginMap

/-!
# The genuine original early angular bound gives the normalized head price

A single physical Cayley change transforms the true early root.
The actual final pole stays below the physical cutoff, so the same
head price is valid with that pole in its denominator.
-/

namespace SPR.N7

/-- Transform the angular bound of the true original first contact
and replace the physical cutoff by the actual final pole. -/
theorem directLast_first_head_bound {h u s w : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hu : h < u) (hs : 2 * u < s)
    (hw : 0 < w) (hw₁ : w < h⁻¹) :
    let U := directCayley h u
    let T := directPhysicalEndpoint h
    2 * U - 2 * (1 + U ^ 2) / (w + U) < (T * s - 4) / (T + s) := by
  let U := directCayley h u
  let T := directPhysicalEndpoint h
  have hUp : 0 < U := div_pos (sub_pos.mpr hu) (by positivity [hh.trans hu])
  have hT : 0 < T := sub_pos.mpr (hh₁.trans ((one_lt_inv₀ hh).mpr hh₁))
  have hu₀ := hh.trans hu
  have hs₀ := (mul_pos (by norm_num : (0 : ℝ) < 2) hu₀).trans hs
  have hmove : (T * (2 * u) - 4) / (T + 2 * u) < (T * s - 4) / (T + s) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hs) (show 0 < T ^ 2 + 4 by positivity)]
  have hcayley : (T * (2 * u) - 4) / (T + 2 * u) = 2 * (U - h) / (1 + h * U) := by
    have hden : 0 < 1 + h * u := by positivity
    have huDen : 0 < 1 + h * U := by positivity
    have hTU : 0 < T + 2 * u := by positivity
    apply (div_eq_div_iff hTU.ne' huDen.ne').mpr
    unfold U directCayley T directPhysicalEndpoint
    field_simp [hh.ne', hden.ne'] <;> ring
  have hfee : 2 * (U - h) / (1 + h * U) = 2 * U - 2 * (1 + U ^ 2) / (h⁻¹ + U) := by
    field_simp [hh.ne', (show 0 < 1 + h * U by positivity).ne',
      (show 0 < h⁻¹ + U by positivity).ne'] <;> ring
  have hgap : 2 * (1 + U ^ 2) / (h⁻¹ + U) < 2 * (1 + U ^ 2) / (w + U) := by
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (add_lt_add_left hw₁ U)
  exact (sub_lt_sub_left hgap (2 * U)).trans (hfee ▸ hcayley ▸ hmove)

end SPR.N7
