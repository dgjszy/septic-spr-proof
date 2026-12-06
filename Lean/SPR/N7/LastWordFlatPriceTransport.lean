import SPR.N7.LastWordDividedDifference
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Both genuine first and last prices in the flat amplitude chart

The original amplitude divided by physical frequency becomes one
positive multiple of the flat amplitude. Every second divided
difference keeps its sign because all three terms acquire the same
projective factor.
-/

namespace SPR.N7

/-- The physical squared frequency from a point in the flat chart. -/
noncomputable def lastWordPhysicalFrequency (T t : ℝ) : ℝ := (T ^ 2 + 4) / (T - t)

/-- The true height at a flat chart point. -/
noncomputable def lastWordFlatAmplitude (t : ℝ) : ℝ := √(t ^ 2 + 4)

/-- The normalized amplitude-to-frequency ratio has one positive
scalar on the entire physical interval before the flat cutoff. -/
theorem lastWordFlat_amplitude_ratio {T t : ℝ} (ht : t < T) :
    √((lastWordPhysicalFrequency T t - T) ^ 2 + 4) / lastWordPhysicalFrequency T t =
      lastWordFlatAmplitude t / lastWordFlatAmplitude T := by
  let A := T ^ 2 + 4
  let q := lastWordPhysicalFrequency T t
  have hA : 0 < A := by unfold A; positivity
  have hq : 0 < q := div_pos hA (sub_pos.mpr ht)
  have hden : 0 < lastWordFlatAmplitude T := Real.sqrt_pos.mpr hA
  apply (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) hq.le)
    (div_nonneg (Real.sqrt_nonneg _) hden.le)).mp
  unfold lastWordFlatAmplitude
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt hA.le]
  change ((((T ^ 2 + 4) / (T - t) - T) ^ 2 + 4) / ((T ^ 2 + 4) / (T - t)) ^ 2) =
    (t ^ 2 + 4) / (T ^ 2 + 4)
  field_simp [hA.ne', sub_ne_zero.mpr ht.ne']
  ring

private theorem lastWord_flat_atom {T x y z a S μ ε : ℝ}
    (hx : x < T) (hy : y < T) (hz : z < T) (ha : a < T)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    ε * (lastWordPhysicalFrequency T x - lastWordPhysicalFrequency T a) * (μ * S) /
        ((lastWordPhysicalFrequency T x - lastWordPhysicalFrequency T y) *
          (lastWordPhysicalFrequency T x - lastWordPhysicalFrequency T z)) =
      ((T - x) * (T - y) * (T - z) * μ / ((T ^ 2 + 4) * (T - a))) *
        (ε * (x - a) * S / ((x - y) * (x - z))) := by
  let A := T ^ 2 + 4
  have hA : 0 < A := by unfold A; positivity
  have he {b : ℝ} (hb : b < T) :
      lastWordPhysicalFrequency T x - lastWordPhysicalFrequency T b =
        A * (x - b) / ((T - x) * (T - b)) := by
    unfold lastWordPhysicalFrequency A
    field_simp [sub_ne_zero.mpr hx.ne', sub_ne_zero.mpr hb.ne']
    ring
  rw [he ha, he hy, he hz]
  change _ = ((T - x) * (T - y) * (T - z) * μ / (A * (T - a))) * _
  field_simp [hA.ne', sub_ne_zero.mpr hx.ne', sub_ne_zero.mpr hy.ne', sub_ne_zero.mpr hz.ne',
    sub_ne_zero.mpr ha.ne', sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxz]

/-- The complete same-node divided differences have the exact common
positive scale. The sign parameter selects either of the two prices. -/
theorem lastWord_flat_divDifference {T x y z a μ ε : ℝ} {S F : ℝ → ℝ}
    (hxy : x < y) (hyz : y < z) (hz : z < T) (ha : a < T)
    (hFx : F (lastWordPhysicalFrequency T x) = μ * S x)
    (hFy : F (lastWordPhysicalFrequency T y) = μ * S y)
    (hFz : F (lastWordPhysicalFrequency T z) = μ * S z) :
    lastWordDD (lastWordPhysicalFrequency T x) (lastWordPhysicalFrequency T y)
        (lastWordPhysicalFrequency T z)
        (fun τ ↦ ε * (τ - lastWordPhysicalFrequency T a) * F τ) =
      ((T - x) * (T - y) * (T - z) * μ / ((T ^ 2 + 4) * (T - a))) *
        lastWordDD x y z (fun t ↦ ε * (t - a) * S t) := by
  have hxz := hxy.trans hyz
  have hy := hyz.trans hz
  have hx := hxy.trans hy
  unfold lastWordDD
  dsimp only
  rw [hFx, hFy, hFz,
    lastWord_flat_atom hx hy hz ha hxy.ne hxz.ne,
    lastWord_flat_atom hy hx hz ha hxy.ne' hyz.ne,
    lastWord_flat_atom hz hx hy ha hxz.ne' hyz.ne']
  ring

/-- The actual physical price keeps its strict sign in the flat chart. -/
theorem lastWord_flat_price_positive {T x y z a μ ε : ℝ} {S F : ℝ → ℝ}
    (hxy : x < y) (hyz : y < z) (hz : z < T) (ha : a < T) (hμ : 0 < μ)
    (hFx : F (lastWordPhysicalFrequency T x) = μ * S x)
    (hFy : F (lastWordPhysicalFrequency T y) = μ * S y)
    (hFz : F (lastWordPhysicalFrequency T z) = μ * S z)
    (hpos : 0 < lastWordDD (lastWordPhysicalFrequency T x) (lastWordPhysicalFrequency T y)
        (lastWordPhysicalFrequency T z) (fun τ ↦ ε * (τ - lastWordPhysicalFrequency T a) * F τ)) :
    0 < lastWordDD x y z (fun t ↦ ε * (t - a) * S t) := by
  rw [lastWord_flat_divDifference hxy hyz hz ha hFx hFy hFz] at hpos
  apply pos_of_mul_pos_right hpos
  have hy := sub_pos.mpr (hyz.trans hz)
  have hx := sub_pos.mpr (hxy.trans (hyz.trans hz))
  exact (div_pos (mul_pos (mul_pos (mul_pos hx hy) (sub_pos.mpr hz)) hμ)
    (mul_pos (by positivity) (sub_pos.mpr ha))).le

end SPR.N7
