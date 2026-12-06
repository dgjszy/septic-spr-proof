import Mathlib.Tactic

/-!
# Two lower bounds on the same terminal distance denominator

The first bound comes from the two filled late offsets. The second
uses the actual first height, with the permitted early angular
loss. The two bounds refer to one unchanged last parameter.
-/

namespace SPR.N7

/-- The exact denominator in the late second-divided-difference term. -/
noncomputable def lastWordTerminalDenominator (h c k W : ℝ) : ℝ :=
  h * (1 + c * k ^ 2) + c * W + h ^ 2 * k ^ 2 / W

/-- The two late offsets give the first strict denominator bound. -/
theorem lastWordTerminal_first_denominator {c h k H W : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hch : c + h = 1) (hk : 0 < k) (hW : 0 < W)
    (hW₁ : 1 + c * k ^ 2 + 2 * H * k < W) :
    1 + c * k ^ 2 + 2 * c * H * k < lastWordTerminalDenominator h c k W := by
  have hbound := mul_lt_mul_of_pos_left hW₁ hc
  have hpos := div_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg k)) hW.le
  unfold lastWordTerminalDenominator
  nlinarith only [hbound, hpos, congrArg (fun x ↦ x * c * k ^ 2) hch, hch]

/-- The exact same first height gives the second strict denominator
bound after charging for the original motion of the early contact. -/
theorem lastWordTerminal_second_denominator {c h k H w M : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hch : c + h = 1) (hk : 0 < k) (hH : 0 < H)
    (hw : 0 < w) (hw₁ : k⁻¹ + c * k + 2 * H < w)
    (hM : 2 * M = w / h + (c - h) * (k⁻¹ + c * k) / c - h / (c * w))
    (hhead : 2 * c * k - 2 * (h + c ^ 2 * k ^ 2) / (w + c * k) < M) :
    let U := 1 + c * k ^ 2 + 2 * H * k
    let B := h + c ^ 2 * k ^ 2
    2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2 -
      4 * c * h * k ^ 2 * B / (U + c * k ^ 2) <
        lastWordTerminalDenominator h c k (k * w) := by
  let N := k⁻¹ + c * k
  let U := 1 + c * k ^ 2 + 2 * H * k
  let B := h + c ^ 2 * k ^ 2
  let W := k * w
  let D := lastWordTerminalDenominator h c k W
  have hW : 0 < W := mul_pos hk hw
  have hB : 0 < B := by unfold B; positivity
  have hsum : 0 < w + c * k := by positivity
  have hU : 0 < U + c * k ^ 2 := by unfold U; positivity
  have hscale : 0 < 2 * c * h * k := by positivity
  have hs :
      (2 * c * k - 2 * B / (w + c * k)) * (2 * c * h * k) <
        M * (2 * c * h * k) := mul_lt_mul_of_pos_right hhead hscale
  have hM' : M * (2 * c * h * k) =
      c * W + h * (c - h) * (1 + c * k ^ 2) - h ^ 2 * k ^ 2 / W := by
    have he : M * (2 * c * h * k) = (2 * M) * (c * h * k) := by ring
    rw [he, hM]
    unfold W
    field_simp [hc.ne', hh.ne', hk.ne', hw.ne'] <;> ring
  have hs' : (2 * c * k - 2 * B / (w + c * k)) * (2 * c * h * k) =
      4 * h * c ^ 2 * k ^ 2 - 4 * c * h * k * B / (w + c * k) := by ring
  rw [hM', hs'] at hs
  have hDen : 2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2 -
      4 * c * h * k * B / (w + c * k) < D := by
    unfold D lastWordTerminalDenominator
    have hrel := congrArg (fun x ↦ h * (c * k ^ 2 - 1) * x) hch
    have hneg : 0 ≤ h ^ 2 * k ^ 2 / W := by positivity
    nlinarith only [hs, hrel, hneg]
  have hW₁ : U + c * k ^ 2 ≤ k * (w + c * k) := by
    have h := mul_lt_mul_of_pos_left hw₁ hk
    rw [mul_add, mul_add, mul_inv_cancel₀ hk.ne'] at h
    unfold U
    linarith only [h]
  have hfrac : 4 * c * h * k * B / (w + c * k) ≤
      4 * c * h * k ^ 2 * B / (U + c * k ^ 2) := by
    calc
      _ = 4 * c * h * k ^ 2 * B / (k * (w + c * k)) := by
        field_simp [hk.ne', hsum.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hU hW₁
  exact (sub_le_sub_left hfrac _).trans_lt hDen

/-- The same genuine denominator also has its exact product form. -/
theorem lastWordTerminal_denominator_product {c h k W : ℝ}
    (hW : W ≠ 0) :
    lastWordTerminalDenominator h c k W = (c * W + h) * (1 + h * k ^ 2 / W) := by
  unfold lastWordTerminalDenominator
  field_simp [hW] <;> ring

end SPR.N7
