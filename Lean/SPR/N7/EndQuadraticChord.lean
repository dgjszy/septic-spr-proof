import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# A quadratic square-root chord on the nonnegative half-axis

The first shared single-end price uses the same inequality for both
quadratic residuals even when the leading term vanishes or the
residual has negative values to the left of the physical origin.
-/

namespace SPR.N7

/-- With a nonnegative linear coefficient, the square-root amplitude
grows at most proportionally to the coordinate. -/
theorem sqrt_quadratic_scaled_le {a b c u v : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 < u) (huv : u < v)
    (hPu : 0 ≤ a * u ^ 2 + b * u + c) (hPv : 0 ≤ a * v ^ 2 + b * v + c) :
    u * Real.sqrt (a * v ^ 2 + b * v + c) ≤
      v * Real.sqrt (a * u ^ 2 + b * u + c) := by
  have hv := hu.trans huv
  have hterm : 0 ≤ b * u * v * (v - u) + c * (v - u) * (v + u) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hu.le) hv.le) (sub_nonneg.mpr huv.le))
      (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr huv.le)) (add_nonneg hv.le hu.le))
  apply (sq_le_sq₀ (mul_nonneg hu.le (Real.sqrt_nonneg _))
    (mul_nonneg hv.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hPu, Real.sq_sqrt hPv]
  nlinarith only [hterm]

/-- A nonnegative quadratic on the closed half-axis satisfies the
signed chord comparison needed by the single-end spectral price. -/
theorem sqrt_quadratic_halfAxis_chord {a b c u v : ℝ}
    (hp : ∀ t ≥ 0, 0 ≤ a * t ^ 2 + b * t + c)
    (hu : 0 < u) (huv : u < v) :
    u * Real.sqrt (a * v ^ 2 + b * v + c) ≤
      (v - u) * Real.sqrt c + v * Real.sqrt (a * u ^ 2 + b * u + c) := by
  let P (t : ℝ) := a * t ^ 2 + b * t + c
  let U := Real.sqrt (P u)
  let V := Real.sqrt (P v)
  let C := Real.sqrt c
  have hv := hu.trans huv
  have hc : 0 ≤ c := by simpa using hp 0 le_rfl
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hu₂ : U ^ 2 = P u := Real.sq_sqrt (hp u hu.le)
  have hv₂ : V ^ 2 = P v := Real.sq_sqrt (hp v hv.le)
  have hc₂ : C ^ 2 = c := Real.sq_sqrt hc
  change u * V ≤ (v - u) * C + v * U
  have compare (h : (u * V - (v - u) * C) ^ 2 ≤ (v * U) ^ 2) :
      u * V ≤ (v - u) * C + v * U := by
    by_cases h₀ : 0 ≤ u * V - (v - u) * C
    · have h' := (sq_le_sq₀ h₀ (mul_nonneg hv.le hU)).mp h
      linarith only [h']
    · have h' := mul_nonneg hv.le hU
      linarith only [lt_of_not_ge h₀, h']
  by_cases hb : 0 ≤ b
  · have hUV : u * V ≤ v * U :=
      sqrt_quadratic_scaled_le hb hc hu huv (hp u hu.le) (hp v hv.le)
    exact hUV.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr huv.le) hC))
  · have hbn := lt_of_not_ge hb
    have ha : 0 < a := by
      by_contra! han
      let t := (c + 1) / (-b)
      have ht : 0 < t := div_pos (by linarith only [hc]) (neg_pos.mpr hbn)
      have hb' : b * t = -(c + 1) := by
        unfold t
        field_simp [hbn.ne]
      have h := hp t ht.le
      rw [hb'] at h
      linarith only [h, mul_nonpos_of_nonpos_of_nonneg han (sq_nonneg t)]
    let t := -b / (2 * a)
    have ht : 0 < t := div_pos (neg_pos.mpr hbn) (mul_pos (by norm_num) ha)
    have hdet : 0 ≤ a * c - (b / 2) ^ 2 := by
      have h := mul_nonneg ha.le (hp t ht.le)
      have he : a * (a * t ^ 2 + b * t + c) = a * c - (b / 2) ^ 2 := by
        unfold t
        field_simp [ha.ne']
        ring
      rwa [he] at h
    have hsq : (c + b * v / 2) ^ 2 ≤ (V * C) ^ 2 := by
      rw [mul_pow, hv₂, hc₂]
      unfold P
      nlinarith only [mul_nonneg (sq_nonneg v) hdet]
    have hmass : 0 ≤ V * C + (c + b * v / 2) := by
      have habs : |c + b * v / 2| ≤ V * C := by
        apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hV hC)).mp
        rwa [sq_abs]
      linarith only [habs, neg_le_abs (c + b * v / 2)]
    apply compare
    have hpaid := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * u)
      (sub_nonneg.mpr huv.le)) hmass
    calc
      _ = (v * U) ^ 2 - 2 * u * (v - u) * (V * C + (c + b * v / 2)) := by
        have he : (u * V - (v - u) * C) ^ 2 =
            u ^ 2 * V ^ 2 + (v - u) ^ 2 * C ^ 2 - 2 * u * (v - u) * (V * C) := by ring
        rw [he, mul_pow v U, hu₂, hv₂, hc₂]
        unfold P
        ring
      _ ≤ _ := sub_le_self _ hpaid

end SPR.N7
