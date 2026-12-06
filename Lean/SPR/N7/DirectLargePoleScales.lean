import SPR.N7.LastWordFlatHeights
import SPR.N7.LastWordLateHeightCharge

/-!
# The original hyperbolic pole parameters give exact physical slopes

The coordinates of the three poles and their residual values use one
positive scale. Both secants and the derivative allowance are kept
in the original physical radius.
-/

namespace SPR.N7

/-- The relative frequency and amplitude associated with one positive pole. -/
theorem lastWord_physical_cayley_distance {α l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    √(lastWordLateDistanceSq α (2 * l) (α + l * (u - u⁻¹))) = l * (u + u⁻¹) := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  unfold lastWordLateDistanceSq
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hu.ne'] <;> ring

/-- The common physical scale cancels in both adjacent distance secants. -/
theorem lastWord_physical_cayley_slope {α l u v : ℝ} (hl : 0 < l) (hu : 0 < u) (huv : u < v) :
    let S (t : ℝ) := √(lastWordLateDistanceSq α (2 * l) t)
    let x := α + l * (u - u⁻¹)
    let y := α + l * (v - v⁻¹)
    (S y - S x) / (y - x) = (u * v - 1) / (u * v + 1) := by
  let S (t : ℝ) := √(lastWordLateDistanceSq α (2 * l) t)
  let x := α + l * (u - u⁻¹)
  let y := α + l * (v - v⁻¹)
  have hx : S x = l * (u + u⁻¹) := lastWord_physical_cayley_distance hl hu
  have hy : S y = l * (v + v⁻¹) := lastWord_physical_cayley_distance hl (hu.trans huv)
  change (S y - S x) / (y - x) = _
  rw [hx, hy]
  have he : y - x = l * ((v - v⁻¹) - (u - u⁻¹)) := by unfold y x; ring
  rw [he, ← mul_sub, mul_div_mul_left _ _ hl.ne']
  simpa only [lastWordFlat_amplitude_cayley hu, lastWordFlat_amplitude_cayley (hu.trans huv)] using
    lastWordFlat_amplitude_secant hu huv

/-- The physical amplitude ratio and the exact angular constant
read the same first two hyperbolic poles. -/
theorem directLast_large_pole_ratio {u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hP : 13 / 2 ≤ u * v) :
    let p := u * v
    let r := (u + u⁻¹) / (v + v⁻¹)
    1 < v ∧ p⁻¹ < r ∧ 2 * (p * r - 1) / (p ^ 2 - 1) = 2 / (v ^ 2 + 1) := by
  let p := u * v
  let r := (u + u⁻¹) / (v + v⁻¹)
  have hv := hu.trans huv
  have hV : 1 < v := by
    have h := mul_lt_mul_of_pos_right huv hv
    apply (sq_lt_sq₀ zero_le_one hv.le).mp
    rw [one_pow]
    nlinarith only [h, hP]
  have hp : 0 < p := mul_pos hu hv
  have hp₂ : 0 < p ^ 2 - 1 := by nlinarith only [hP, sq_nonneg (p - 13 / 2)]
  have hQ : 0 < v ^ 2 + 1 := by positivity
  have hE : p * r - 1 = (p ^ 2 - 1) / (v ^ 2 + 1) := by
    have h : v + v⁻¹ = (v ^ 2 + 1) / v := by field_simp [hv.ne'] <;> ring
    unfold r
    rw [h]
    unfold p
    field_simp [hu.ne', hv.ne', hQ.ne'] <;> ring
  have hPr : 1 < p * r := by
    have h := div_pos hp₂ hQ
    linarith only [hE, h]
  have hr : p⁻¹ < r := by
    rw [← one_div]
    apply (div_lt_iff₀ hp).mpr
    simpa only [one_div, mul_comm] using hPr
  refine ⟨hV, hr, ?_⟩
  rw [hE, ← mul_div_assoc, div_div]
  change 2 * (p ^ 2 - 1) / ((v ^ 2 + 1) * (p ^ 2 - 1)) = 2 / (v ^ 2 + 1)
  exact mul_div_mul_right _ _ hp₂.ne'

end SPR.N7
