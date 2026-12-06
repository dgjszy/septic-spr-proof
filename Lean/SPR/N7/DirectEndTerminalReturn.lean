import SPR.N7.DirectEndRootReadout
import SPR.N7.LastWordTerminalWidthBounds
import SPR.N7.LastWordTerminalMotion

/-!
# The certified terminal inequality pays for the two actual late gaps

The exact secant and both true lower bounds on its denominator give
the numerical comparison on the physical long branch. The last
real contact remains part of the moving-point threshold.
-/

namespace SPR.N7

/-- The two genuine terminal gap ratios are bounded by the same
quantities used in the certified terminal comparison. -/
theorem directEnd_terminal_ratios_le {y d z f Z J J' : ℝ}
    (hyd : y < d) (hdz : d < z) (hzf : z < f)
    (hZ : 0 < Z) (hZgap : Z ≤ z - d) (hJ : 0 ≤ J) (hJJ : J ≤ J') :
    min ((d - y) / (f - y)) (J * (z - d) / (f - d)) ≤
      min J' ((d - y) / (d - y + Z)) := by
  apply le_min
  · apply (min_le_right _ _).trans
    have hD := sub_pos.mpr (hdz.trans hzf)
    exact ((div_le_iff₀ hD).mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hzf.le _) hJ)).trans hJJ
  · apply (min_le_left _ _).trans
    have hD := sub_pos.mpr hyd
    apply div_le_div_of_nonneg_left hD.le (add_pos hD hZ)
    linarith only [hZgap, hzf]

/-- With the actual first height and the same two late offsets,
the exact original secant is bounded by the polynomial comparison. -/
theorem directEnd_terminal_secant_le {c k H w M : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 13 / 15) (hk : 0 < k) (hk₁ : k < 1) (hH : 0 < H) (hH₁ : H < 1)
    (hw : k⁻¹ + c * k + 2 * H < w)
    (hM : 2 * M = w / (1 - c) + (c - (1 - c)) * (k⁻¹ + c * k) / c - (1 - c) / (c * w))
    (hs : 2 * c * k - 2 * ((1 - c) + c ^ 2 * k ^ 2) / (w + c * k) < M) :
    let h := 1 - c
    let u := c * k
    let v := k⁻¹
    let x := u - h / u
    let y := v - h / v
    let z := w - h / w
    let d := v + u + H
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let a := (S y - S x) / (y - x)
    let j := ((S z - S y) / (z - y) - a) / (z - x)
    let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
    let D₀ := 1 + c * k ^ 2 + 2 * c * H * k
    let D₁ := 2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2 -
      4 * c * h * k ^ 2 * (h + c ^ 2 * k ^ 2) / (1 + c * k ^ 2 + 2 * H * k + c * k ^ 2)
    let F := j * (d - x) * (d - y) / (S y + a * (d - y))
    0 < F ∧ F ≤ 2 * h * (k * (k + H)) * (1 + c * H * k) / (((3 * D₀ + 2 * D₁) / 5) * L) := by
  let h := 1 - c
  let u := c * k
  let v := k⁻¹
  let x := u - h / u
  let y := v - h / v
  let z := w - h / w
  let d := v + u + H
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let a := (S y - S x) / (y - x)
  let j := ((S z - S y) / (z - y) - a) / (z - x)
  let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
  let D₀ := 1 + c * k ^ 2 + 2 * c * H * k
  let W := 1 + c * k ^ 2 + 2 * H * k + c * k ^ 2
  let B := h + c ^ 2 * k ^ 2
  let D₁ := 2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2 - 4 * c * h * k ^ 2 * B / W
  let N := 2 * h * (k * (k + H)) * (1 + c * H * k)
  let F := j * (d - x) * (d - y) / (S y + a * (d - y))
  let D := lastWordTerminalDenominator h c k (k * w)
  have hc' : c < 1 := hc₁.trans_lt (by norm_num)
  have hh : 0 < h := sub_pos.mpr hc'
  have hch : c + h = 1 := by unfold h; ring
  have hwv : v < w := by
    unfold v
    linarith only [hw, mul_pos hc hk, hH]
  have hw₀ := (inv_pos.mpr hk).trans hwv
  have huv : u < v := by
    unfold u v
    have h₁ := mul_lt_mul_of_pos_right hc' hk
    have h₂ := (one_lt_inv₀ hk).mpr hk₁
    rw [one_mul] at h₁
    exact h₁.trans (hk₁.trans h₂)
  have hD₀ : 0 < D₀ := by unfold D₀; positivity
  have hD₀' : D₀ < D := by
    have h := mul_lt_mul_of_pos_left hw hk
    rw [mul_add, mul_add, mul_inv_cancel₀ hk.ne'] at h
    exact lastWordTerminal_first_denominator hc hh hch hk (mul_pos hk hw₀)
      (by linarith only [h])
  have hD₁' : D₁ < D := lastWordTerminal_second_denominator hc hh hch hk hH hw₀ hw hM hs
  have hD := hD₀.trans hD₀'
  have hD₁ : 0 < D₁ := by
    have hck : c * k ^ 2 < 1 := by
      have h := (sq_lt_sq₀ hk.le zero_le_one).mpr hk₁
      rw [one_pow] at h
      exact (mul_lt_mul_of_pos_right hc' (sq_pos_of_pos hk)).trans (by simpa using h)
    have hB : B ≤ 1 := by
      unfold B h
      nlinarith only [mul_pos hc (sub_pos.mpr hck)]
    have hW : 1 ≤ W := by
      unfold W
      linarith only [mul_nonneg hc.le (sq_nonneg k), mul_nonneg hH.le hk.le]
    have ha : B / W ≤ 1 := (div_le_one (zero_lt_one.trans_le hW)).mpr (hB.trans hW)
    have he : 4 * c * h * k ^ 2 * B / W = (4 * c * h * k ^ 2) * (B / W) := by ring
    have hmul := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4 * c * h * k ^ 2 by positivity)
    have hPos := mul_pos (sq_pos_of_pos hh) (sub_pos.mpr hck)
    unfold D₁
    rw [he]
    nlinarith only [hmul, hPos, congrArg (fun t : ℝ ↦ t * (c * h * k ^ 2)) hch]
  have hL : 0 < L := by
    have h := (mul_lt_mul_of_pos_right hH₁ hk).trans (by simpa using hk₁)
    unfold L
    nlinarith only [h, mul_nonneg hc.le (sq_nonneg k),
      mul_nonneg (mul_nonneg hc.le hH.le) hk.le]
  have hRead : F = N / (D * L) := by
    have hs' := lastWordTerminal_exact_secant hc hh hch hk hk₁ hH hH₁ huv hwv
    simpa only [F, j, x, y, d, a, z, S, u, v, N, D, L, add_comm (c * k) k⁻¹] using hs'
  have hAvg : (3 * D₀ + 2 * D₁) / 5 ≤ D := by linarith only [hD₀', hD₁']
  have hAvg₀ : 0 < (3 * D₀ + 2 * D₁) / 5 := by positivity
  have hN : 0 < N := by unfold N; positivity
  change 0 < F ∧ F ≤ N / (((3 * D₀ + 2 * D₁) / 5) * L)
  rw [hRead]
  exact ⟨div_pos hN (mul_pos hD hL),
    div_le_div_of_nonneg_left hN.le (mul_pos hAvg₀ hL) (mul_le_mul_of_nonneg_right hAvg hL.le)⟩

end SPR.N7
