import SPR.N7.DirectLastFlatHeadGeometry
import SPR.N7.DirectLastShiftFirstPrice

/-!
# The actual small-product cubic has origin below one half

The high-origin exclusion forces the true quadratic early interval.
A leftward comparison to the half-origin chart preserves the strict
first price. Its saturated height then lies below the same early root.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The real first contact excludes every origin parameter at least one half. -/
theorem DirectLastNormalizedChart.origin_lt_half_of_quadratic {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q)
    (hP : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
      lastWordCayleyCoordinate N.center (Q.p 1 / N.scale) < 13 / 2)
    (hFirst : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) < 1)
    (hSq : (lastWordCayleyCoordinate N.center 0) ^ 2 < 1 / 3)
    (hEarly : 4 < 3 * N.center ^ 2 →
      2 * lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) < Q.x 0 / N.scale - N.center) :
    lastWordCayleyCoordinate N.center 0 < 1 / 2 := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let p (i : Fin 3) := Q.p i / N.scale
  let u (i : Fin 3) := lastWordCayleyCoordinate A (p i)
  let s := Q.x 0 / N.scale
  let o := A - 3 / 2
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  change h < 1 / 2
  by_contra! hb
  have hAh := directLast_endpoint_readout A
  change A = h⁻¹ - h at hAh
  have hAh' : A * h = 1 - h ^ 2 := by rw [hAh, sub_mul, inv_mul_cancel₀ hh.ne', pow_two]
  change h ^ 2 < 1 / 3 at hSq
  have hA₂ : 4 < 3 * A ^ 2 := by
    have hS : (2 / 3 : ℝ) ^ 2 < (1 - h ^ 2) ^ 2 := by
      apply (sq_lt_sq₀ (by norm_num) (by linarith only [hSq])).mpr
      linarith only [hSq]
    have hProduct : A ^ 2 * h ^ 2 = (1 - h ^ 2) ^ 2 := by rw [← mul_pow, hAh']
    by_contra! hcontra
    have h := mul_le_mul (show A ^ 2 ≤ 4 / 3 by linarith only [hcontra]) hSq.le
      (sq_nonneg h) (by norm_num : (0 : ℝ) ≤ 4 / 3)
    nlinarith only [hS, hProduct, h]
  have hEarly := hEarly hA₂
  change 2 * u 0 < s - A at hEarly
  have ho : o ≤ 0 := by
    have hi := (inv_le_inv₀ hh (by norm_num : (0 : ℝ) < 1 / 2)).mpr hb
    norm_num at hi
    unfold o
    linarith only [hAh, hi, hb]
  have hp (i : Fin 3) : 0 < p i :=
    div_pos (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))) N.scale_pos
  have hps : p 0 < s := div_lt_div_of_pos_right Q.p_first N.scale_pos
  have hsp : s < p 1 := div_lt_div_of_pos_right
    ((Q.x_order (by decide : (0 : Fin 7) < 1)).trans Q.first_p) N.scale_pos
  have hP₁ : p 1 < p 2 := div_lt_div_of_pos_right (Q.p_order (by decide : (1 : Fin 3) < 2)) N.scale_pos
  have hPrice := directLast_shift_first_price (hp 0) hps hsp hP₁ ho N.head_prices.1
  have hCenter : A - o = 3 / 2 := by unfold o; ring
  rw [hCenter] at hPrice
  have hPos (i : Fin 3) : 0 < p i - o := sub_pos.mpr (ho.trans_lt (hp i))
  have hs : 0 < s - o := sub_pos.mpr (ho.trans_lt ((hp 0).trans hps))
  have hHead := directLast_flat_first_price (hPos 0) (sub_lt_sub_right (hps.trans hsp) o)
    (sub_lt_sub_right hP₁ o) hs hPrice
  have hFreq := directLast_flat_relative (A := (3 / 2 : ℝ)) hs
  rw [show s - o - 3 / 2 = s - A by unfold o; ring] at hFreq
  rw [hFreq] at hHead
  have hCayley : lastWordCayleyCoordinate (3 / 2) 0 = 1 / 2 := by
    apply (lastWordCayleyFrequency_strictMono (3 / 2 : ℝ)).injOn
      (lastWordCayleyCoordinate_pos _ _) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [lastWordCayleyFrequency_coordinate]
    norm_num [lastWordCayleyFrequency]
  have hRead (i : Fin 3) : lastWordCayleyCoordinate (3 / 2) (p i - o) = u i := by
    apply (lastWordCayleyFrequency_strictMono (3 / 2 : ℝ)).injOn
      (lastWordCayleyCoordinate_pos _ _) (lastWordCayleyCoordinate_pos _ _)
    rw [lastWordCayleyFrequency_coordinate]
    have hU := lastWordCayleyFrequency_coordinate A (p i)
    change A + u i - (u i)⁻¹ = p i at hU
    unfold lastWordCayleyFrequency o
    linarith only [hU]
  let w := lastWordFlatPole (3 / 2) (p 2 - o)
  have hGeom (i : Fin 3) := directLast_flat_pole_geometry (A := (3 / 2 : ℝ)) (hPos i)
  have hPole (i : Fin 3) : lastWordFlatPole (3 / 2) (p i - o) = directCayley (1 / 2) (u i) := by
    have h := (hGeom i).2.2.2.1
    rw [hCayley, hRead] at h
    exact h
  rw [hPole 0, hPole 1] at hHead
  have hu : 1 / 2 < u 0 := hb.trans_lt (lastWordCayleyCoordinate_strictMono A (hp 0))
  have huv : u 0 < u 1 := lastWordCayleyCoordinate_strictMono A (hps.trans hsp)
  have hw : 0 < w := (hGeom 2).2.1
  have hw₁ : w ≤ (1 / 2 : ℝ)⁻¹ := by simpa only [hCayley] using (hGeom 2).2.2.1.le
  have hSat := directLast_first_height_saturate (by norm_num : (0 : ℝ) < 1 / 2)
    hu huv hw hw₁ hP.le
  have hCap := directLast_half_origin_height_lt hu hFirst.le
  norm_num at hSat
  have hLow := directLast_relativeFrequency_lt
    (show 0 < (3 / 2 : ℝ) + 2 * u 0 by linarith only [hu]) hEarly
  have h₁ := ((hHead.trans_le hSat).trans hCap).trans hLow
  exact lt_irrefl _ h₁

end SPR.N7
