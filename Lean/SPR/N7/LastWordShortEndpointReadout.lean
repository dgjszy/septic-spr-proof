import SPR.N7.LastWordFlatHeights
import SPR.N7.LastWordShortWindowMonotonicity

/-!
# Exact short-window readings at the sum of the early parameters

The same hyperbolic pole parameters determine the affine distance,
its positive endpoint value, and the second divided difference.
No late contact or physical cutoff is changed.
-/

namespace SPR.N7

/-- The two early poles give the exact affine distance at the end of
 the short window and its strict positivity throughout the window. -/
theorem lastWord_short_affine_endpoint {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    let x := u - u⁻¹
    let y := v - v⁻¹
    let N := u + v
    let S := lastWordFlatAmplitude
    let m := (S y - S x) / (y - x)
    let L (t : ℝ) := S x + m * (t - x)
    L N = N ∧ ∀ t ∈ Set.Icc y N, 0 < L t := by
  let x := u - u⁻¹
  let y := v - v⁻¹
  let N := u + v
  let S := lastWordFlatAmplitude
  let m := (S y - S x) / (y - x)
  let L (t : ℝ) := S x + m * (t - x)
  have hv := hu.trans huv
  have hxS : S x = u + u⁻¹ := lastWordFlat_amplitude_cayley hu
  have hyS : S y = v + v⁻¹ := lastWordFlat_amplitude_cayley hv
  have hm := lastWordFlat_amplitude_secant hu huv
  change m = _ at hm
  have hxy : x < y := sub_lt_sub huv ((inv_lt_inv₀ hv hu).mpr huv)
  have hyN : y < N := by unfold y N; linarith only [hu, inv_pos.mpr hv]
  have hLN : L N = N := by
    unfold L
    rw [hm, hxS]
    unfold N x
    field_simp [hu.ne', (show 0 < u * v + 1 by positivity).ne']
    ring
  have hLy : L y = S y := by
    unfold L m
    field_simp [(sub_pos.mpr hxy).ne']
    ring
  refine ⟨hLN, ?_⟩
  intro t ht
  change 0 < L t
  have he : L t = ((N - t) * L y + (t - y) * L N) / (N - y) := by
    unfold L
    field_simp [(sub_pos.mpr hyN).ne']
    ring
  rw [he, hLy, hLN, hyS]
  apply div_pos _ (sub_pos.mpr hyN)
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (add_pos hv (inv_pos.mpr hv)).le
  have h₂ := mul_nonneg (sub_nonneg.mpr ht.1) (add_pos hu hv).le
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst t
    change 0 < (N - N) * (v + v⁻¹) + (N - y) * N
    simp only [sub_self, zero_mul, zero_add]
    exact mul_pos (sub_pos.mpr hyN) (add_pos hu hv)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (add_pos hv (inv_pos.mpr hv))) h₂

/-- The actual three pole parameters give the exact divided difference
and the endpoint shape factor. -/
theorem lastWord_short_endpoint_factors {u v w : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    let x := u - u⁻¹
    let y := v - v⁻¹
    let z := w - w⁻¹
    let N := u + v
    let S := lastWordFlatAmplitude
    let m := (S y - S x) / (y - x)
    let j := ((S z - S y) / (z - y) - m) / (z - x)
    let L := S x + m * (N - x)
    let b := √((S x / S y) * ((N - y) / (N - x)))
    0 < j ∧
      j * (N - x) * (N - y) / L = 2 * (1 + u * v) * w / ((1 + u * w) * (1 + v * w) * N) ∧
      b = √((1 + u ^ 2) / (1 + v ^ 2)) := by
  let x := u - u⁻¹
  let y := v - v⁻¹
  let z := w - w⁻¹
  let N := u + v
  let S := lastWordFlatAmplitude
  let m := (S y - S x) / (y - x)
  let j := ((S z - S y) / (z - y) - m) / (z - x)
  let L := S x + m * (N - x)
  let b := √((S x / S y) * ((N - y) / (N - x)))
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have huz := huv.trans hvw
  have hj : j = 2 * u * v * w / ((1 + u * v) * (1 + u * w) * (1 + v * w)) := by
    unfold j m
    change
      ((lastWordFlatAmplitude (w - w⁻¹) - lastWordFlatAmplitude (v - v⁻¹)) /
        ((w - w⁻¹) - (v - v⁻¹)) -
        (lastWordFlatAmplitude (v - v⁻¹) - lastWordFlatAmplitude (u - u⁻¹)) /
          ((v - v⁻¹) - (u - u⁻¹))) / (z - x) = _
    rw [lastWordFlat_amplitude_secant hu huv, lastWordFlat_amplitude_secant hv hvw]
    have hzₓ : z - x = (w - u) * (1 + u * w) / (u * w) := by
      unfold z x
      field_simp [hu.ne', hw.ne']
      ring
    rw [hzₓ]
    field_simp [hu.ne', hw.ne', (sub_pos.mpr huz).ne',
      (show 0 < u * v + 1 by positivity).ne', (show 0 < 1 + u * v by positivity).ne',
      (show 0 < 1 + u * w by positivity).ne', (show 0 < v * w + 1 by positivity).ne',
      (show 0 < 1 + v * w by positivity).ne']
    ring
  have hL : L = N := (lastWord_short_affine_endpoint hu huv).1
  have hN : 0 < N := add_pos hu hv
  have hNx : N - x = v + u⁻¹ := by unfold N x; ring
  have hNy : N - y = u + v⁻¹ := by unfold N y; ring
  refine ⟨?_, ?_, ?_⟩
  · change 0 < j
    rw [hj]
    positivity
  · change j * (N - x) * (N - y) / L = _
    rw [hj, hL, hNx, hNy]
    field_simp [hu.ne', hv.ne', hN.ne', (show 0 < 1 + u * v by positivity).ne',
      (show 0 < 1 + u * w by positivity).ne', (show 0 < 1 + v * w by positivity).ne']
    ring
  · change b = _
    unfold b
    congr 1
    rw [hNx, hNy, show S x = u + u⁻¹ from lastWordFlat_amplitude_cayley hu,
      show S y = v + v⁻¹ from lastWordFlat_amplitude_cayley hv]
    field_simp [hu.ne', hv.ne', (show 0 < 1 + v ^ 2 by positivity).ne',
      (add_pos hv (inv_pos.mpr hv)).ne']
    ring

/-- Dropping the positive first-pole correction bounds the same
endpoint secant without changing the last pole in the source. -/
theorem lastWord_short_secant_simple {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hvw : v < w) :
    2 * (1 + u * v) * w / ((1 + u * w) * (1 + v * w) * (u + v)) < 2 / (v * (u + v)) := by
  have hw := hv.trans hvw
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have he : 0 < (1 + u * w) * (1 + v * w) - (1 + u * v) * w * v := by
    nlinarith only [mul_pos hu hw,
      mul_pos (mul_pos (mul_pos hu hv) hw) (sub_pos.mpr hvw)]
  nlinarith only [mul_pos (add_pos hu hv) he]

end SPR.N7
