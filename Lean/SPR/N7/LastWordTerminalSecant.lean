import Mathlib.Analysis.SpecialFunctions.Sqrt
import SPR.N7.LastWordTerminalWidthBounds

/-!
# The exact terminal divided difference

The same three positive reference parameters determine both
secants of the distance. Their difference and the same lower
physical window give the numerator and denominator used in the
terminal polynomial.
-/

namespace SPR.N7

/-- A positive hyperbolic parameter gives its exact scaled distance. -/
theorem lastWordScaled_distance {h q : ℝ} (hh : 0 < h) (hq : 0 < q) :
    √((q - h / q) ^ 2 + 4 * h) = q + h / q := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (add_pos hq (div_pos hh hq)).le).mp
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hq.ne'] <;> ring

/-- The true distance secant has the same two physical parameters. -/
theorem lastWordScaled_distance_secant {h u v : ℝ} (hh : 0 < h) (hu : 0 < u) (huv : u < v) :
    let x := u - h / u
    let y := v - h / v
    (√(y ^ 2 + 4 * h) - √(x ^ 2 + 4 * h)) / (y - x) =
      (u * v - h) / (u * v + h) := by
  let x := u - h / u
  let y := v - h / v
  have hv := hu.trans huv
  have hx : √(x ^ 2 + 4 * h) = u + h / u := lastWordScaled_distance hh hu
  have hy : √(y ^ 2 + 4 * h) = v + h / v := lastWordScaled_distance hh hv
  have he : y - x = (v - u) * (u * v + h) / (u * v) := by
    unfold y x
    field_simp [hu.ne', hv.ne']
    ring
  have hn : (v + h / v) - (u + h / u) = (v - u) * (u * v - h) / (u * v) := by
    field_simp [hu.ne', hv.ne']
    ring
  change (√(y ^ 2 + 4 * h) - √(x ^ 2 + 4 * h)) / (y - x) = _
  rw [hx, hy, hn, he]
  field_simp [(sub_pos.mpr huv).ne', (mul_pos hu hv).ne', (add_pos (mul_pos hu hv) hh).ne']

/-- The original terminal correction, with the same last parameter,
is the exact distance second divided difference times the two gaps. -/
theorem lastWordTerminal_exact_secant {h c k H w : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hch : c + h = 1) (hk : 0 < k)
    (hk₁ : k < 1) (hH : 0 < H) (hH₁ : H < 1)
    (hUV : c * k < k⁻¹) (hVW : k⁻¹ < w) :
    let u := c * k
    let v := k⁻¹
    let x := u - h / u
    let y := v - h / v
    let z := w - h / w
    let d := u + v + H
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let a := (S y - S x) / (y - x)
    let b := (S z - S y) / (z - y)
    let J := (b - a) / (z - x)
    let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
    J * (d - x) * (d - y) / (S y + a * (d - y)) =
      2 * h * (k * (k + H)) * (1 + c * H * k) /
        (lastWordTerminalDenominator h c k (k * w) * L) := by
  let u := c * k
  let v := k⁻¹
  let x := u - h / u
  let y := v - h / v
  let z := w - h / w
  let d := u + v + H
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let a := (S y - S x) / (y - x)
  let b := (S z - S y) / (z - y)
  let J := (b - a) / (z - x)
  let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
  have hu : 0 < u := mul_pos hc hk
  have hv : 0 < v := inv_pos.mpr hk
  have hw : 0 < w := hv.trans hVW
  have huv : u * v = c := by unfold u v; rw [mul_assoc, mul_inv_cancel₀ hk.ne', mul_one]
  have huz : u < w := hUV.trans hVW
  have hSw : S y = v + h / v := lastWordScaled_distance hh hv
  have ha : a = c - h := by
    change (√(y ^ 2 + 4 * h) - √(x ^ 2 + 4 * h)) / (y - x) = _
    rw [lastWordScaled_distance_secant hh hu hUV, huv, hch, div_one]
  have hb : b = (v * w - h) / (v * w + h) := lastWordScaled_distance_secant hh hv hVW
  have hzx : z - x = (w - u) * (u * w + h) / (u * w) := by
    unfold z x
    field_simp [hw.ne', hu.ne']
    ring
  have hden := add_pos (mul_pos hv hw) hh
  have he : b - a = 2 * h * v * (w - u) / (v * w + h) := by
    rw [ha, hb]
    field_simp [hden.ne']
    linear_combination (2 * h) * huv + (h - v * w) * hch
  have hJ : J = 2 * h * u * v * w / ((u * w + h) * (v * w + h)) := by
    unfold J
    rw [he, hzx]
    field_simp [(sub_pos.mpr huz).ne', (mul_pos hu hw).ne',
      (add_pos (mul_pos hu hw) hh).ne', hden.ne'] <;> ring
  have hdx : d - x = 1 / u + H := by
    unfold d x
    field_simp [hu.ne']
    linarith only [huv, hch]
  have hdy : d - y = k + H := by
    unfold d y u v
    rw [div_inv_eq_mul]
    linear_combination k * hch
  have hL : 0 < L := by
    have hprod : H * k < 1 :=
      (mul_lt_mul_of_pos_right hH₁ hk).trans_le (by simpa only [one_mul] using hk₁.le)
    have hnon := mul_nonneg hc.le (sq_nonneg k)
    have hadd := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le) hH.le) hk.le
    unfold L
    nlinarith only [hprod, hnon, hadd]
  have hChord : S y + a * (d - y) = L / k := by
    rw [hSw, ha, hdy]
    unfold L v
    rw [div_inv_eq_mul]
    field_simp [hk.ne']
    linear_combination -(H * k) * hch
  change J * (d - x) * (d - y) / (S y + a * (d - y)) = _
  rw [hJ, hdx, hChord, hdy, lastWordTerminal_denominator_product (mul_pos hk hw).ne']
  change _ = 2 * h * (k * (k + H)) * (1 + c * H * k) /
    (((c * (k * w) + h) * (1 + h * k ^ 2 / (k * w))) * L)
  have hzD : 0 < 1 + h * k ^ 2 / (k * w) := by positivity
  have hcD : 0 < c * (k * w) + h := by positivity
  unfold u v at *
  field_simp [hc.ne', hk.ne', hw.ne', hL.ne', hzD.ne', hcD.ne', hden.ne'] <;> ring

end SPR.N7
