import SPR.N7.LastWordLateTransport

/-!
# The late even interpolation cost under the true reciprocal change

All three residual distances are evaluated at the same poles.
The same reciprocal scale transforms the affine interpolation and
its second divided difference, and then cancels from the cost.
-/

namespace SPR.N7

/-- An exact normalized amplitude reads the same residual distance
in the original reciprocal coordinate. -/
theorem lastWordLatePhysical_amplitude {m T h v : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hv : v < T) :
    √(lastWordLateDistanceSq (lastWordLatePhysicalCenter m T h) (lastWordLatePhysicalRadius m T h)
      (lastWordLatePhysical m T v)) =
      (m / √(T ^ 2 + 4 * h)) * √(v ^ 2 + 4 * h) / (T - v) := by
  rw [lastWordLatePhysical_distance hh hv]
  have hT : 0 < T ^ 2 + 4 * h := by positivity
  have hS : 0 < v ^ 2 + 4 * h := by positivity
  have ht := sub_pos.mpr hv
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hT.le, Real.sqrt_sq ht.le,
    Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  have hroot := (Real.sqrt_pos.mpr hT).ne'
  field_simp [hroot, ht.ne']

/-- A single distance secant in the reciprocal coordinate. -/
theorem lastWordLatePhysical_distance_secant {m T u v Su Sv k : ℝ}
    (hm : 0 < m) (huv : u < v) (hv : v < T) :
    (k * Sv / (T - v) - k * Su / (T - u)) /
      (lastWordLatePhysical m T v - lastWordLatePhysical m T u) =
      (k / m) * (Sv + (T - v) * ((Sv - Su) / (v - u))) := by
  have hu := huv.trans hv
  rw [lastWordLatePhysical_sub hu hv]
  field_simp [hm.ne', (sub_pos.mpr huv).ne', (sub_pos.mpr hv).ne', (sub_pos.mpr hu).ne']
  ring

/-- The flat and physical interpolation costs are the same values
with the exact endpoint factor. -/
theorem lastWordLatePhysical_interpolation_cost {m T x y d z Sx Sy Sz k : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hxy : x < y) (hyd : y < d) (hdz : d < z) (hz : z < T) :
    let p := lastWordLatePhysical m T
    let ax := k * Sx / (T - x)
    let ay := k * Sy / (T - y)
    let az := k * Sz / (T - z)
    let l := Sx + ((Sy - Sx) / (y - x)) * (d - x)
    let j := ((Sz - Sy) / (z - y) - (Sy - Sx) / (y - x)) / (z - x)
    let lp := ax + ((ay - ax) / (p y - p x)) * (p d - p x)
    let jp := ((az - ay) / (p z - p y) - (ay - ax) / (p y - p x)) / (p z - p x)
    lp = k * l / (T - d) ∧
      jp * (p d - p x) * (p z - p d) / lp = j * (d - x) * (z - d) * (T - y) / (l * (T - d)) := by
  let p := lastWordLatePhysical m T
  let ax := k * Sx / (T - x)
  let ay := k * Sy / (T - y)
  let az := k * Sz / (T - z)
  let l := Sx + ((Sy - Sx) / (y - x)) * (d - x)
  let j := ((Sz - Sy) / (z - y) - (Sy - Sx) / (y - x)) / (z - x)
  let lp := ax + ((ay - ax) / (p y - p x)) * (p d - p x)
  let jp := ((az - ay) / (p z - p y) - (ay - ax) / (p y - p x)) / (p z - p x)
  have hd := hdz.trans hz
  have hy := hyd.trans hd
  have hx := hxy.trans hy
  have hxz := hxy.trans (hyd.trans hdz)
  have hyz := hyd.trans hdz
  have hsec := lastWordLatePhysical_distance_secant (Su := Sx) (Sv := Sy) (k := k) hm hxy hy
  have hsecY := lastWordLatePhysical_distance_secant (Su := Sy) (Sv := Sz) (k := k) hm hyz hz
  have hsecY' : (az - ay) / (p z - p y) = (k / m) * (Sy + (T - y) * ((Sz - Sy) / (z - y))) := by
    change (az - ay) / (p z - p y) = _ at hsecY
    rw [hsecY]
    field_simp [hm.ne', (sub_pos.mpr hyz).ne']
    ring
  have hL : lp = k * l / (T - d) := by
    unfold lp
    change (ay - ax) / (p y - p x) = _ at hsec
    rw [hsec, lastWordLatePhysical_sub hx hd]
    unfold l ax
    field_simp [hm.ne', (sub_pos.mpr hxy).ne', (sub_pos.mpr hx).ne', (sub_pos.mpr hd).ne']
    ring
  have hJ : jp = (k * (T - x) * (T - y) * (T - z) / m ^ 2) * j := by
    unfold jp j
    change (ay - ax) / (p y - p x) = _ at hsec
    rw [hsec, hsecY', lastWordLatePhysical_sub hx hz]
    field_simp [hm.ne', (sub_pos.mpr hxy).ne', (sub_pos.mpr hyz).ne',
      (sub_pos.mpr hx).ne', (sub_pos.mpr hz).ne', (sub_pos.mpr hxz).ne']
    ring
  refine ⟨hL, ?_⟩
  change jp * (p d - p x) * (p z - p d) / lp = j * (d - x) * (z - d) * (T - y) / (l * (T - d))
  rw [hJ, hL, lastWordLatePhysical_sub hx hd, lastWordLatePhysical_sub hd hz]
  by_cases hl : l = 0
  · simp [hl]
  field_simp [hm.ne', hk.ne', hl, (sub_pos.mpr hx).ne', (sub_pos.mpr hd).ne', (sub_pos.mpr hz).ne']

end SPR.N7
