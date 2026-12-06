import SPR.N7.LastWordShortEndpointReturn
import SPR.N7.LastWordShortLateChart
import SPR.N7.LastWordLateTransport

/-!
# The zero-constant short-window deficit pays the full late secant

The same two early roots bound the deficit, and the ordinary
middle-pole bounds pay the secant at the right endpoint. The
actual late contact on the whole short interval inherits the comparison.
-/

namespace SPR.N7

/-- The full secant cost is paid at the actual short-window contact. -/
theorem zeroConstant_flat_short_return {u v w s a d e f κ : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hR : 3 < v ^ 2) (hp : v ^ 2 ≤ 25 / 4 → 2 < (u * v) * v ^ 2)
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
    0 < L ∧ 0 < J ∧ J < 1 - (S d ^ 2 / S y ^ 2) / (U d / U y) := by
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
  have hN : j * (N - x) * (N - y) / L N < (2 - G) * b N / (1 + b N) ^ 2 := by
    change j * (N - x) * (N - y) / L N = _ at hEq
    change b N = _ at hb
    rw [hEq, hb]
    exact lastWord_short_endpoint_return hu huv hvw hR hp
  have hFee := lastWord_short_fee_endpoint (r := S x / S y) hxy hyd hNd
      (div_pos (hS x) (hS y)) (hS x) hj'.le hLd hLN hN
  have hPos : 0 < J := div_pos (mul_pos (mul_pos hj' (sub_pos.mpr (hxy.trans hyd)))
    (sub_pos.mpr hyd)) hLd
  have hDef := lastWordFlat_short_late hu huv hxs hsa hay hyd hNd hde hef hκ hX hY
  exact ⟨hLd, hPos, hFee.trans hDef⟩

/-- At the same flat points the comparison of two physical heights
is the exact squared-amplitude quotient from the short fee proof. -/
theorem lastWordFlat_actual_height_ratio {x s a y d h : ℝ}
    (hh : 0 < h) (hxs : x < s) (hsa : s < a) (hay : a < y) (hyd : y < d) :
    let U (t : ℝ) := (t - s) * (t - a) / (t - x)
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    lastWordFlatLateHeight h x s a y / lastWordFlatLateHeight h x s a d =
      (S d ^ 2 / S y ^ 2) / (U d / U y) := by
  let U (t : ℝ) := (t - s) * (t - a) / (t - x)
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  have hu {t : ℝ} (ht : a < t) : 0 < U t := by
    unfold U
    exact div_pos (mul_pos (sub_pos.mpr (hsa.trans ht)) (sub_pos.mpr ht))
      (sub_pos.mpr (hxs.trans (hsa.trans ht)))
  have hs₂ (t : ℝ) : S t ^ 2 = t ^ 2 + 4 * h := Real.sq_sqrt (by positivity)
  have hH (t : ℝ) : lastWordFlatLateHeight h x s a t = U t / S t ^ 2 := by
    rw [hs₂]
    unfold U lastWordFlatLateHeight
    rw [div_div]
  change lastWordFlatLateHeight h x s a y / lastWordFlatLateHeight h x s a d =
    (S d ^ 2 / S y ^ 2) / (U d / U y)
  rw [hH y, hH d, hs₂ d, hs₂ y]
  have hY := (hu hay).ne'
  have hD := (hu (hay.trans hyd)).ne'
  generalize U y = A at hY ⊢
  generalize U d = B at hD ⊢
  field_simp [hY, hD, (show 0 < y ^ 2 + 4 * h by positivity).ne',
    (show 0 < d ^ 2 + 4 * h by positivity).ne'] <;> ring

/-- At any actual cutoff beyond the last pole, a strict full secant
payment suffices for the moving-point inequality with allowance one. -/
theorem lastWord_flat_short_motion {y d z T L₀ J : ℝ}
    (hyd : y < d) (hdz : d < z) (hzT : z < T) (hj : 0 ≤ J)
    (hFee : J < 1 - L₀) :
    let s := (T - y) * (1 - L₀) / (d - y)
    let χ := J * (z - d) * (T - y) / ((d - y) * (T - d))
    0 < s ∧ min 1 χ ≤ s := by
  let s := (T - y) * (1 - L₀) / (d - y)
  let χ := J * (z - d) * (T - y) / ((d - y) * (T - d))
  have hTy := sub_pos.mpr (hyd.trans (hdz.trans hzT))
  have hTd := sub_pos.mpr (hdz.trans hzT)
  have hdy := sub_pos.mpr hyd
  have hs : 0 < s := div_pos (mul_pos hTy (hj.trans_lt hFee)) hdy
  have hCut : (z - d) / (T - d) ≤ 1 := (div_le_one hTd).mpr (sub_le_sub_right hzT.le _)
  have hA : J * ((z - d) / (T - d)) ≤ J := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hCut hj
  have hEq : χ = (T - y) * (J * ((z - d) / (T - d))) / (d - y) := by
    unfold χ
    field_simp [hTd.ne', hdy.ne'] <;> ring
  change 0 < s ∧ min 1 χ ≤ s
  rw [hEq]
  exact ⟨hs, (min_le_right _ _).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hA.trans hFee.le) hTy.le) hdy.le)⟩

end SPR.N7
