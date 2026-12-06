import SPR.N7.DirectLastShortPrice
import SPR.N7.LastWordZeroConstantShortReturn

/-!
# The direct half-secant throughout the short late interval

The endpoint comparison propagates to every genuine shorter late
window. The actual first two pole products supply the strict deficit.
-/

namespace SPR.N7

/-- The direct short window pays half the true interpolation charge. -/
theorem directLast_flat_short_return {u v w h s a d e f κ : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hv : 4 / 3 ≤ v) (hh : 0 < h) (hw : w < h⁻¹) (hSum : 16 / 9 ≤ h + v)
    (hxs : u - u⁻¹ < s) (hsa : s < a) (hay : a < v - v⁻¹)
    (hyd : v - v⁻¹ < d) (hNd : d ≤ u + v) (hde : d < e) (hef : e < f)
    (hκ : 0 < κ)
    (hX :
      let x := u - u⁻¹
      (s - x) * (a - x) * (f - x) = κ * (d - x) * (e - x) * lastWordFlatAmplitude x)
    (hY :
      let y := v - v⁻¹
      (y - s) * (y - a) * (f - y) = κ * (d - y) * (e - y) * lastWordFlatAmplitude y) :
    let x := u - u⁻¹
    let y := v - v⁻¹
    let z := w - w⁻¹
    let S := lastWordFlatAmplitude
    let m := (S y - S x) / (y - x)
    let j := ((S z - S y) / (z - y) - m) / (z - x)
    let L := S x + m * (d - x)
    let U (t : ℝ) := (t - s) * (t - a) / (t - x)
    let J := j * (d - x) * (d - y) / L
    0 < L ∧ 0 < J ∧ (1 / 2) * J < 1 - (S d ^ 2 / S y ^ 2) / (U d / U y) := by
  let x := u - u⁻¹
  let y := v - v⁻¹
  let z := w - w⁻¹
  let N := u + v
  let S := lastWordFlatAmplitude
  let m := (S y - S x) / (y - x)
  let j := ((S z - S y) / (z - y) - m) / (z - x)
  let L (t : ℝ) := S x + m * (t - x)
  let U (t : ℝ) := (t - s) * (t - a) / (t - x)
  let J := j * (d - x) * (d - y) / L d
  let G := max 0 (lastWordShortGamma (u / v) (v⁻¹ ^ 2))
  let b (t : ℝ) := √((S x / S y) * ((t - y) / (t - x)))
  have hxy : x < y := hxs.trans (hsa.trans hay)
  have hS (t : ℝ) : 0 < S t := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨_, hL⟩ := lastWord_short_affine_endpoint hu huv
  have hLd : 0 < L d := hL d ⟨hyd.le, hNd⟩
  have hLN : 0 < L N := hL N ⟨hyd.le.trans hNd, le_rfl⟩
  obtain ⟨hj, hEq, hb⟩ := lastWord_short_endpoint_factors hu huv hvw
  have hj' : 0 < j := hj
  have hN : (j / 2) * (N - x) * (N - y) / L N < (2 - G) * b N / (1 + b N) ^ 2 := by
    have he : (j / 2) * (N - x) * (N - y) / L N =
        (j * (N - x) * (N - y) / L N) / 2 := by ring
    rw [he]
    change j * (N - x) * (N - y) / L N = _ at hEq
    change b N = _ at hb
    rw [hEq, hb]
    have hPrice := directLast_short_endpoint_fee hu huv hvw hv hh hw hSum
    convert hPrice using 1 <;> ring
  have hFee := lastWord_short_fee_endpoint (r := S x / S y) hxy hyd hNd
      (div_pos (hS x) (hS y)) (hS x) (div_nonneg hj'.le (by norm_num : (0 : ℝ) ≤ 2)) hLd hLN hN
  have hJ : (j / 2) * (d - x) * (d - y) / L d = (1 / 2) * J := by unfold J; ring
  rw [hJ] at hFee
  have hPos : 0 < J := div_pos (mul_pos (mul_pos hj' (sub_pos.mpr (hxy.trans hyd)))
    (sub_pos.mpr hyd)) hLd
  have hDef := lastWordFlat_short_late hu huv hxs hsa hay hyd hNd hde hef hκ hX hY
  exact ⟨hLd, hPos, hFee.trans hDef⟩

end SPR.N7
