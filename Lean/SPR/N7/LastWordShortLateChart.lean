import SPR.N7.LastWordShortDistanceMargin
import SPR.N7.LastWordFlatHeights

/-!
# The actual short late window and the two preceding pole distances

On the branch below the sum of the first two pole parameters,
the exact relative gap and the early amplitude ratio meet the
scalar two-early-root estimate.
-/

namespace SPR.N7

/-- The complete short window gives the precise strict deficit of
the same late amplitude quotient. -/
theorem lastWordFlat_short_late {u v s a d e f k : ℝ}
    (hu : 0 < u) (huv : u < v)
    (hxs : u - u⁻¹ < s) (hsa : s < a) (hay : a < v - v⁻¹)
    (hyd : v - v⁻¹ < d) (hN : d ≤ u + v) (hde : d < e) (hef : e < f)
    (hk : 0 < k)
    (hX :
      let x := u - u⁻¹
      (s - x) * (a - x) * (f - x) = k * (d - x) * (e - x) * lastWordFlatAmplitude x)
    (hY :
      let y := v - v⁻¹
      (y - s) * (y - a) * (f - y) = k * (d - y) * (e - y) * lastWordFlatAmplitude y) :
    let x := u - u⁻¹
    let y := v - v⁻¹
    let S := lastWordFlatAmplitude
    let U (t : ℝ) := (t - s) * (t - a) / (t - x)
    let b := √((S x / S y) * ((d - y) / (d - x)))
    let G := max 0 (lastWordShortGamma (u / v) (v⁻¹ ^ 2))
    (2 - G) * b / (1 + b) ^ 2 < 1 - (S d ^ 2 / S y ^ 2) / (U d / U y) := by
  let x := u - u⁻¹
  let y := v - v⁻¹
  let S := lastWordFlatAmplitude
  let U (t : ℝ) := (t - s) * (t - a) / (t - x)
  let A := u / v
  let K := v⁻¹ ^ 2
  let E := y - x
  let L := (d - y) / E
  let R := S x / S y
  let B := √(R * L / (1 + L))
  let T := √(R * (1 + 1 / L))
  let G := max 0 (lastWordShortGamma A K)
  have hv := hu.trans huv
  have hxy := hxs.trans (hsa.trans hay)
  have hE : 0 < E := sub_pos.mpr hxy
  have hL : 0 < L := div_pos (sub_pos.mpr hyd) hE
  have hA : 0 < A := div_pos hu hv
  have hA₁ : A < 1 := (div_lt_one hv).mpr huv
  have hK : 0 < K := sq_pos_of_pos (inv_pos.mpr hv)
  have hS (t : ℝ) : 0 < S t := Real.sqrt_pos.mpr (by positivity)
  have hS₂ (t : ℝ) : S t ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hSx : S x = u + u⁻¹ := lastWordFlat_amplitude_cayley hu
  have hSy : S y = v + v⁻¹ := lastWordFlat_amplitude_cayley hv
  have hR : 0 < R := div_pos (hS x) (hS y)
  have hl : L ≤ A / (1 - A) := by
    have hGap : E = (v - u) * (1 + u * v) / (u * v) := by
      unfold E y x
      field_simp [hu.ne', hv.ne'] <;> ring
    have he : (u + v - y) / E = A / (1 - A) := by
      rw [hGap]
      unfold A y
      field_simp [hu.ne', hv.ne', (sub_pos.mpr huv).ne',
        (show 0 < 1 + u * v by positivity).ne'] <;> ring
    unfold L
    rw [← he]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hN y) hE.le
  have hr : R = (A + K / A) / (1 + K) := by
    unfold R A K
    rw [hSx, hSy]
    field_simp [hu.ne', hv.ne', (add_pos hv (inv_pos.mpr hv)).ne',
      (add_pos zero_lt_one hK).ne'] <;> ring
  have htcoef :
      E * (u + v + y) / S y ^ 2 - 1 - R =
        (A + K) * (1 - A ^ 2 - 2 * A - 2 * K) / (A * (1 + K) ^ 2) := by
    rw [hSy, hr]
    unfold A K E y x
    field_simp [hu.ne', hv.ne', (add_pos hv (inv_pos.mpr hv)).ne',
      (add_pos zero_lt_one hK).ne'] <;> ring
  have hcoeff : E * (d + y) / S y ^ 2 ≤ 1 + R + G * T := by
    have hInv : A⁻¹ ≤ 1 + 1 / L := by
      have he := (le_div_iff₀ (sub_pos.mpr hA₁)).mp hl
      field_simp [hA.ne', hL.ne']
      nlinarith only [he]
    have hT : √(R / A) ≤ T := by
      unfold T
      rw [div_eq_mul_inv]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv hR.le)
    have hp : lastWordShortGamma A K * √(R / A) ≤ G * T :=
      mul_le_mul (le_max_right _ _) hT (Real.sqrt_nonneg _) (le_max_left _ _)
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hN y) hE.le) (sq_nonneg (S y))
    have hE' := lastWord_short_excess_exact hA hK
    dsimp only at hE'
    rw [← htcoef, ← hr] at hE'
    rw [add_comm y d, add_comm y (u + v)] at h
    linarith only [h, hE', hp]
  have hD : S d ^ 2 / S y ^ 2 = 1 + L * (E * (d + y) / S y ^ 2) := by
    rw [hS₂ d, hS₂ y]
    unfold L
    have hden : 0 < y ^ 2 + 4 := by positivity
    field_simp [hden.ne', hE.ne'] <;> ring
  have hD' : S d ^ 2 / S y ^ 2 ≤ 1 + L * (1 + R + G * T) := by
    rw [hD]
    linarith only [mul_le_mul_of_nonneg_left hcoeff hL.le]
  have hAM := lastWord_early_root_distance_gt hxs hsa hay hyd hde hef (hS x) (hS y) hk hX hY
  have hAM' : (1 + L) * (1 + B) ^ 2 < U d / U y := hAM
  have hB : B = √((S x / S y) * ((d - y) / (d - x))) := by
    have hDX := sub_pos.mpr (hxy.trans hyd)
    have hJoin : 1 + L = (d - x) / E := by
      have he : d - x = E + (d - y) := by unfold E; ring
      unfold L
      rw [he, add_div, div_self hE.ne']
    have he : L / (1 + L) = (d - y) / (d - x) := by
      rw [hJoin]
      unfold L
      rw [div_div_div_cancel_right₀ hE.ne']
    unfold B R
    rw [mul_div_assoc, he]
  change (2 - G) * √((S x / S y) * ((d - y) / (d - x))) /
    (1 + √((S x / S y) * ((d - y) / (d - x)))) ^ 2 < 1 - (S d ^ 2 / S y ^ 2) / (U d / U y)
  rw [← hB]
  exact lastWord_short_deficit hL hR (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (div_pos (sq_pos_of_pos (hS d)) (sq_pos_of_pos (hS y)))
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity)) hAM' hD'

end SPR.N7
