import SPR.N7.LastWordTerminalSecant
import SPR.N7.OriginLastClosedParameterRegion

/-!
# Two strict lower bounds for the same late denominator

The filled offsets bound the final pole from below. The actual first
height gives the other bound. Both retain the reciprocal of the
same last pole before averaging.
-/

namespace SPR.N7

/-- The average of the two geometric denominator bounds is the
strict rational lower bound used by the terminal polynomial. -/
theorem originLast_terminal_denominator {c k ℓ w M : ℝ}
    (hc : 0 < c) (hc₁ : c < 1) (hk : 0 < k) (hℓ : 0 ≤ ℓ) (hw : 0 < w)
    (hlow : 1 + (c + 2 * ℓ) * k ^ 2 ≤ k * w)
    (hhigh : k * w < (7 + 10 * ((1 + ℓ) * k ^ 2)) / 7)
    (hM : 2 * M = w / (1 - c) + (c - (1 - c)) * (k⁻¹ + c * k) / c -
      (1 - c) / (c * w))
    (hhead : 2 * c * k < M) :
    let h := 1 - c
    let t := k ^ 2
    let W := 7 + 10 * ((1 + ℓ) * t)
    let B := W * (1 + 2 * h ^ 2 +
      (c * (1 + 2 * ℓ) + 2 * h * c * (1 + c)) * t) + 21 * h ^ 2 * t
    B / (2 * W) < lastWordTerminalDenominator h c k (k * w) := by
  let h := 1 - c
  let t := k ^ 2
  let W := 7 + 10 * ((1 + ℓ) * t)
  let B := W * (1 + 2 * h ^ 2 +
    (c * (1 + 2 * ℓ) + 2 * h * c * (1 + c)) * t) + 21 * h ^ 2 * t
  let z := k * w
  let D := lastWordTerminalDenominator h c k z
  let a := h ^ 2 * t / z
  have hh : 0 < h := sub_pos.mpr hc₁
  have hW : 0 < W := by unfold W t; positivity
  have hz : 0 < z := mul_pos hk hw
  have hfrac : 7 * (h ^ 2 * t) / W < a := by
    unfold a
    rw [mul_comm, ← div_div_eq_mul_div, show W / (7 : ℝ) = W / 7 from rfl]
    exact div_lt_div_of_pos_left (by positivity) hz hhigh
  have h₁ : 1 + c * (1 + 2 * ℓ) * t + a ≤ D := by
    have hprod := mul_le_mul_of_nonneg_left hlow hc.le
    unfold D lastWordTerminalDenominator a
    change _ ≤ h * (1 + c * t) + c * z + h ^ 2 * t / z
    unfold h at *
    linarith only [hprod]
  have hm : 2 * M = w / h - (1 - 2 * c) * (1 / k + c * k) / c - h / (c * w) := by
    unfold h
    rw [hM, one_div, show c - (1 - c) = -(1 - 2 * c) by ring, neg_mul, neg_div]
    ring
  have hr := originLast_firstHeight_width_readout hh hc hk hw hm hhead
  change h * (1 - 2 * c) * (1 + c * t) + 4 * h * c ^ 2 * t + a < c * z at hr
  have h₂ : 2 * h ^ 2 + 2 * h * c * (1 + c) * t + 2 * a < D := by
    unfold D lastWordTerminalDenominator a at *
    unfold h at *
    linarith only [hr]
  change B / (2 * W) < D
  apply (div_lt_iff₀ (by positivity : 0 < 2 * W)).mpr
  have hsum : 1 + 2 * h ^ 2 +
      (c * (1 + 2 * ℓ) + 2 * h * c * (1 + c)) * t + 3 * a < 2 * D := by
    linarith only [h₁, h₂]
  have hv := mul_lt_mul_of_pos_left hsum hW
  have hfrac' := (div_lt_iff₀ hW).mp hfrac
  unfold B
  linarith only [hv, hfrac']

end SPR.N7
