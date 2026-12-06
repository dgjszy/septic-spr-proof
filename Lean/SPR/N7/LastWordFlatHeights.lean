import SPR.N7.LastWordFlatPriceTransport
import SPR.N7.LastWordCayleyLift

/-!
# The two strict prices give a single explicit flat height

The three ordinary positive Cayley parameters read the two secants
of the same amplitude. Their second divided difference is strictly
positive and its first moment gives the exact common height.
-/

namespace SPR.N7

/-- The height of a point on the strictly positive Cayley sheet. -/
theorem lastWordFlat_amplitude_cayley {u : ℝ} (hu : 0 < u) :
    lastWordFlatAmplitude (u - u⁻¹) = u + u⁻¹ := by
  unfold lastWordFlatAmplitude
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (add_pos hu (inv_pos.mpr hu)).le).mp
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hu.ne']
  ring

/-- One secant of the physical amplitude keeps only the product of
its two original positive sheet parameters. -/
theorem lastWordFlat_amplitude_secant {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    (lastWordFlatAmplitude (v - v⁻¹) - lastWordFlatAmplitude (u - u⁻¹)) /
        ((v - v⁻¹) - (u - u⁻¹)) = (u * v - 1) / (u * v + 1) := by
  have hv := hu.trans huv
  have hL : ((v - v⁻¹) - (u - u⁻¹)) = (v - u) * (u * v + 1) / (u * v) := by
    field_simp [hu.ne', hv.ne']
    ring
  have hN : (v + v⁻¹) - (u + u⁻¹) = (v - u) * (u * v - 1) / (u * v) := by
    field_simp [hu.ne', hv.ne']
    ring
  rw [lastWordFlat_amplitude_cayley hu, lastWordFlat_amplitude_cayley hv, hL, hN]
  field_simp [(mul_pos hu hv).ne', sub_ne_zero.mpr huv.ne', (show 0 < u * v + 1 by positivity).ne']

/-- The explicit form of the second divided difference as the difference
of two first secants, with the same strictly positive full gap. -/
theorem lastWordDD_secants {x y z : ℝ} (hxy : x < y) (hyz : y < z) (F : ℝ → ℝ) :
    lastWordDD x y z F =
      ((F z - F y) / (z - y) - (F y - F x) / (y - x)) / (z - x) := by
  have hxz := hxy.trans hyz
  unfold lastWordDD
  field_simp [sub_ne_zero.mpr hxy.ne, sub_ne_zero.mpr hxy.ne',
    sub_ne_zero.mpr hyz.ne, sub_ne_zero.mpr hyz.ne', sub_ne_zero.mpr hxz.ne,
    sub_ne_zero.mpr hxz.ne']
  ring

/-- Multiplying the amplitude by its frequency adds the last secant
to the exact first-moment correction. -/
theorem lastWordDD_mul_first {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (F : ℝ → ℝ) (a : ℝ) :
    lastWordDD x y z (fun t ↦ (t - a) * F t) =
      (x - a) * lastWordDD x y z F + (F z - F y) / (z - y) := by
  have hxz := hxy.trans hyz
  unfold lastWordDD
  field_simp [sub_ne_zero.mpr hxy.ne, sub_ne_zero.mpr hxy.ne',
    sub_ne_zero.mpr hyz.ne, sub_ne_zero.mpr hyz.ne', sub_ne_zero.mpr hxz.ne,
    sub_ne_zero.mpr hxz.ne']
  ring

/-- The signed first price is the first-height deficit times a
strictly positive divided difference. -/
theorem lastWordFlat_first_price_formula {u v w : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    let x := u - u⁻¹
    let y := v - v⁻¹
    let z := w - w⁻¹
    let M := (x + y + z + (u * v * w - (u * v * w)⁻¹)) / 2
    let J := (2 * u * v * w) / ((1 + u * v) * (1 + u * w) * (1 + v * w))
    0 < J ∧ ∀ s : ℝ, lastWordDD x y z (fun t ↦ (t - s) * lastWordFlatAmplitude t) =
      (M - s) * J := by
  let x := u - u⁻¹
  let y := v - v⁻¹
  let z := w - w⁻¹
  let J := (2 * u * v * w) / ((1 + u * v) * (1 + u * w) * (1 + v * w))
  let M := (x + y + z + (u * v * w - (u * v * w)⁻¹)) / 2
  let S := lastWordFlatAmplitude
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hxy : x < y := by
    simpa only [x, y, lastWordCayleyFrequency, zero_add] using
      (lastWordCayleyFrequency_strictMono 0) hu hv huv
  have hyz : y < z := by
    simpa only [y, z, lastWordCayleyFrequency, zero_add] using
      (lastWordCayleyFrequency_strictMono 0) hv hw hvw
  have hP : 0 < (1 + u * v) * (1 + u * w) * (1 + v * w) := by positivity
  have hJ : 0 < J := div_pos (by positivity) hP
  have hs₁ : (S y - S x) / (y - x) = (u * v - 1) / (u * v + 1) :=
    lastWordFlat_amplitude_secant hu huv
  have hs₂ : (S z - S y) / (z - y) = (v * w - 1) / (v * w + 1) :=
    lastWordFlat_amplitude_secant hv hvw
  have hzone : z - x = (w - u) * (u * w + 1) / (u * w) := by
    unfold z x
    field_simp [hu.ne', hw.ne']
    ring
  have hJ' : lastWordDD x y z S = J := by
    rw [lastWordDD_secants hxy hyz, hs₁, hs₂, hzone]
    unfold J
    field_simp [(show 0 < v * w + 1 by positivity).ne', (show 0 < u * w + 1 by positivity).ne',
      (show 0 < u * v + 1 by positivity).ne', (mul_pos hu hw).ne',
      sub_ne_zero.mpr (huv.trans hvw).ne']
    ring
  have hJM : (S z - S y) / (z - y) = (M - x) * J := by
    rw [hs₂]
    unfold M x y z J
    field_simp [hu.ne', hv.ne', hw.ne', hP.ne',
      (show 0 < v * w + 1 by positivity).ne', (show 0 < 1 + v * w by positivity).ne',
      (show 0 < 1 + u * v by positivity).ne', (show 0 < 1 + u * w by positivity).ne']
    ring

  refine ⟨hJ, fun s ↦ ?_⟩
  change lastWordDD x y z (fun t ↦ (t - s) * S t) = (M - s) * J
  rw [lastWordDD_mul_first hxy hyz, hJ', hJM]
  ring

/-- Both exact simultaneous bounds use the one same height determined by
the three actual flat pole parameters. -/
theorem lastWordFlat_two_heights {u v w s f : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hs : let x := u - u⁻¹; let y := v - v⁻¹; let z := w - w⁻¹
      0 < lastWordDD x y z (fun t ↦ (t - s) * lastWordFlatAmplitude t))
    (hf : let x := u - u⁻¹; let y := v - v⁻¹; let z := w - w⁻¹
      0 < lastWordDD x y z (fun t ↦ (f - t) * lastWordFlatAmplitude t)) :
    let x := u - u⁻¹
    let y := v - v⁻¹
    let z := w - w⁻¹
    let M := (x + y + z + (u * v * w - (u * v * w)⁻¹)) / 2
    s < M ∧ M < f := by
  let x := u - u⁻¹
  let y := v - v⁻¹
  let z := w - w⁻¹
  let M := (x + y + z + (u * v * w - (u * v * w)⁻¹)) / 2
  let J := (2 * u * v * w) / ((1 + u * v) * (1 + u * w) * (1 + v * w))
  let S := lastWordFlatAmplitude
  obtain ⟨hJ, hPrice⟩ := lastWordFlat_first_price_formula hu huv hvw
  change 0 < lastWordDD x y z (fun t ↦ (t - s) * S t) at hs
  change 0 < lastWordDD x y z (fun t ↦ (f - t) * S t) at hf
  rw [hPrice s] at hs
  have hf' : lastWordDD x y z (fun t ↦ (f - t) * S t) =
      -lastWordDD x y z (fun t ↦ (t - f) * S t) := by unfold lastWordDD; ring
  rw [hf', hPrice f] at hf
  change 0 < -((M - f) * J) at hf
  have hfM : 0 < (f - M) * J := by linarith only [hf]
  exact ⟨sub_pos.mp (pos_of_mul_pos_left hs hJ.le), sub_pos.mp (pos_of_mul_pos_left hfM hJ.le)⟩

end SPR.N7
