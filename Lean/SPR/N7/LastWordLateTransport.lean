import SPR.N7.LastWordLateAngle
import SPR.N7.LastWordLateHeightCharge

/-!
# Exact transport of the same late source and residual

The one reciprocal chart moves the pole and the genuine contact
positions with a common positive scale. It preserves the height
ratio and turns the angular fee into the rational flat expression.
-/

namespace SPR.N7

/-- The original positive frequency at the flat coordinate below the cutoff. -/
noncomputable def lastWordLatePhysical (m T v : ℝ) : ℝ := m / (T - v)

/-- The original real part of the complex residual pole. -/
noncomputable def lastWordLatePhysicalCenter (m T h : ℝ) : ℝ := m * T / (T ^ 2 + 4 * h)

/-- The original positive imaginary part of the same pole. -/
noncomputable def lastWordLatePhysicalRadius (m T h : ℝ) : ℝ := m * (2 * √h) / (T ^ 2 + 4 * h)

/-- The same original width-independent late height in the flat coordinate. -/
noncomputable def lastWordFlatLateHeight (h x s a v : ℝ) : ℝ :=
  ((v - s) * (v - a)) / ((v - x) * (v ^ 2 + 4 * h))

/-- The exact positive frequency differences are read on one physical scale. -/
theorem lastWordLatePhysical_sub {m T u v : ℝ} (hu : u < T) (hv : v < T) :
    lastWordLatePhysical m T v - lastWordLatePhysical m T u =
      m * (v - u) / ((T - v) * (T - u)) := by
  unfold lastWordLatePhysical
  field_simp [(sub_pos.mpr hu).ne', (sub_pos.mpr hv).ne']
  ring

/-- The exact squared distance to the true conjugate residual pole. -/
theorem lastWordLatePhysical_distance {m T h v : ℝ} (hh : 0 < h) (hv : v < T) :
    lastWordLateDistanceSq (lastWordLatePhysicalCenter m T h) (lastWordLatePhysicalRadius m T h)
      (lastWordLatePhysical m T v) =
    m ^ 2 * (v ^ 2 + 4 * h) / ((T ^ 2 + 4 * h) * (T - v) ^ 2) := by
  have hK : 0 < T ^ 2 + 4 * h := by positivity
  have hs₂ := Real.sq_sqrt hh.le
  unfold lastWordLateDistanceSq lastWordLatePhysicalCenter lastWordLatePhysicalRadius lastWordLatePhysical
  field_simp [hK.ne', (sub_pos.mpr hv).ne']
  linear_combination 4 * (m ^ 2 * (T - v) ^ 2) * hs₂

/-- After the same reciprocal change, no new phase term enters the angular fee. -/
theorem lastWordLatePhysical_angle {m T h v : ℝ} (hm : 0 < m) (hh : 0 < h) (hv : v < T) :
    let p := lastWordLatePhysical m T v
    let α := lastWordLatePhysicalCenter m T h
    let β := lastWordLatePhysicalRadius m T h
    p * (p - α) / lastWordLateDistanceSq α β p = 1 + lastWordFlatAngleIncrement T h v := by
  have hK : 0 < T ^ 2 + 4 * h := by positivity
  have hS : 0 < v ^ 2 + 4 * h := by positivity
  dsimp only
  rw [lastWordLatePhysical_distance hh hv]
  unfold lastWordLatePhysical lastWordLatePhysicalCenter lastWordFlatAngleIncrement
  field_simp [hK.ne', hS.ne', hm.ne', (sub_pos.mpr hv).ne'] <;> ring

/-- A single positive constant multiplies the whole genuine height
on the late window. In ratios this constant cancels. -/
theorem lastWordLatePhysical_height {m T h x s a v : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hxs : x < s) (hsa : s < a) (hav : a < v) (hv : v < T) :
    let p := lastWordLatePhysical m T
    let α := lastWordLatePhysicalCenter m T h
    let β := lastWordLatePhysicalRadius m T h
    lastWordLateHeight 0 (p x) (p s) (p a) α β (p v) =
      ((T - x) * (T ^ 2 + 4 * h) / ((T - s) * (T - a))) *
        lastWordFlatLateHeight h x s a v := by
  have hx := hxs.trans (hsa.trans (hav.trans hv))
  have hs := hsa.trans (hav.trans hv)
  have ha := hav.trans hv
  have hxv := hxs.trans (hsa.trans hav)
  have hK : 0 < T ^ 2 + 4 * h := by positivity
  have hS : 0 < v ^ 2 + 4 * h := by positivity
  dsimp only
  unfold lastWordLateHeight lastWordFlatLateHeight
  rw [lastWordLatePhysical_distance hh hv, sub_zero, lastWordLatePhysical_sub hs hv,
    lastWordLatePhysical_sub ha hv, lastWordLatePhysical_sub hx hv]
  unfold lastWordLatePhysical
  field_simp [hK.ne', hS.ne', hm.ne', (sub_pos.mpr hx).ne', (sub_pos.mpr hs).ne',
    (sub_pos.mpr ha).ne', (sub_pos.mpr hv).ne', (sub_pos.mpr hxv).ne'] <;> ring

/-- The actual derivative fee uses the same late-height ratio after
the common physical scale cancels. -/
theorem lastWordLatePhysical_slope {m T h x s a y d : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hxs : x < s) (hsa : s < a) (hay : a < y)
    (hyd : y < d) (hd : d < T) :
    let p := lastWordLatePhysical m T
    let α := lastWordLatePhysicalCenter m T h
    let β := lastWordLatePhysicalRadius m T h
    let H := lastWordFlatLateHeight h x s a
    lastWordLateHeightSlope 0 (p x) (p s) (p a) α β (p y) (p d) =
      (T - y) * (1 - H y / H d) / (d - y) := by
  let p := lastWordLatePhysical m T
  let H := lastWordFlatLateHeight h x s a
  let K := (T - x) * (T ^ 2 + 4 * h) / ((T - s) * (T - a))
  have hy := hyd.trans hd
  have hHd : 0 < H d := by
    unfold H lastWordFlatLateHeight
    exact div_pos (mul_pos (sub_pos.mpr (hsa.trans (hay.trans hyd))) (sub_pos.mpr (hay.trans hyd)))
      (mul_pos (sub_pos.mpr (hxs.trans (hsa.trans (hay.trans hyd)))) (by positivity))
  have hK : 0 < K := by
    unfold K
    exact div_pos (mul_pos (sub_pos.mpr (hxs.trans (hsa.trans (hay.trans hy)))) (by positivity))
      (mul_pos (sub_pos.mpr (hsa.trans (hay.trans hy))) (sub_pos.mpr (hay.trans hy)))
  dsimp only
  unfold lastWordLateHeightSlope
  rw [lastWordLatePhysical_height hm hh hxs hsa hay hy,
    lastWordLatePhysical_height hm hh hxs hsa (hay.trans hyd) hd, sub_zero,
    lastWordLatePhysical_sub hy hd]
  change p d * (1 - K * H y / (K * H d)) / (m * (d - y) / ((T - d) * (T - y))) =
    (T - y) * (1 - H y / H d) / (d - y)
  rw [mul_div_mul_left _ _ hK.ne']
  unfold p lastWordLatePhysical
  field_simp [hm.ne', hHd.ne', (sub_pos.mpr hy).ne', (sub_pos.mpr hd).ne', (sub_pos.mpr hyd).ne'] <;> ring

end SPR.N7
