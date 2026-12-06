import SPR.N7.DirectLastHeadCaps
import SPR.N7.DirectLastRegularGeometry

/-!
# The first height on the actual flat chart

The true physical origin specifies the flat endpoint and each
reference pole. The strict first F02 price keeps the exact first
height under that same positive frequency change.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The normalized physical center is the endpoint of its original origin parameter. -/
theorem directLast_endpoint_readout (A : ℝ) :
    A = directPhysicalEndpoint (lastWordCayleyCoordinate A 0) := by
  have h := lastWordCayleyFrequency_coordinate A 0
  unfold directPhysicalEndpoint lastWordCayleyFrequency at *
  linarith only [h]

/-- An original positive center has an origin parameter below one. -/
theorem directLast_origin_lt_one {A : ℝ} (hA : 0 < A) :
    lastWordCayleyCoordinate A 0 < 1 := by
  let h := lastWordCayleyCoordinate A 0
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hT : A = h⁻¹ - h := directLast_endpoint_readout A
  change h < 1
  by_contra! hb
  have hi := (inv_le_one₀ hh).mpr hb
  linarith only [hT, hA, hi, hb]

/-- The flat frequency expressed relative to the original residual center. -/
theorem directLast_flat_relative {A a : ℝ} (ha : 0 < a) :
    lastWordFlatFrequency A a = directLastRelativeFrequency A (a - A) := by
  unfold lastWordFlatFrequency directLastRelativeFrequency
  rw [show A + (a - A) = a by ring]
  field_simp [ha.ne']
  ring

/-- The physical origin parameter reads every flat reference pole,
with positive poles below its reciprocal. -/
theorem directLast_flat_pole_geometry {A a : ℝ} (ha : 0 < a) :
    let h := lastWordCayleyCoordinate A 0
    let p := lastWordCayleyCoordinate A a
    let u := lastWordFlatPole A a
    h < p ∧ 0 < u ∧ u < h⁻¹ ∧ u = directCayley h p ∧
      lastWordFlatFrequency A a = u - u⁻¹ := by
  have hp := lastWordCayleyCoordinate_strictMono A ha
  have hh : 0 < lastWordCayleyCoordinate A 0 := lastWordCayleyCoordinate_pos _ _
  have he := lastWordFlat_pole_at_physical (T := A) ha
  change lastWordFlatPole A a = directFlatParameter _ _ at he
  obtain ⟨hu, hw⟩ := directFlatParameter_mem hh hp
  have h := lastWordCayleyFrequency_coordinate 0 (lastWordFlatFrequency A a)
  rw [lastWordCayleyFrequency, zero_add] at h
  exact ⟨hp, he.symm ▸ hu, he.symm ▸ hw, he, h.symm⟩

/-- The exact first head price belongs to the same positive normalization. -/
theorem DirectLastNormalizedChart.flat_first_height {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) :
    let A := N.center
    let u (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
    lastWordFlatFrequency A (Q.x 0 / N.scale) < directLastFirstHeight (u 0) (u 1) (u 2) := by
  have hp (i : Fin 3) : 0 < Q.p i / N.scale :=
    div_pos (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))) N.scale_pos
  have hxs := div_pos (Q.x_pos 0) N.scale_pos
  have hxf := div_pos (Q.x_pos 6) N.scale_pos
  have h₀ := div_lt_div_of_pos_right (Q.p_order (by decide : (0 : Fin 3) < 1)) N.scale_pos
  have h₁ := div_lt_div_of_pos_right (Q.p_order (by decide : (1 : Fin 3) < 2)) N.scale_pos
  have h := (lastWordFlat_physical_heights (hp 0) h₀ h₁ hxs hxf N.head_prices.1 N.head_prices.2).1
  dsimp only at h ⊢
  rw [(directLast_flat_pole_geometry (A := N.center) (hp 0)).2.2.2.2,
    (directLast_flat_pole_geometry (A := N.center) (hp 1)).2.2.2.2,
    (directLast_flat_pole_geometry (A := N.center) (hp 2)).2.2.2.2] at h
  exact h

/-- The middle-window thresholds on the actual small-origin cubic branch. -/
theorem DirectLastNormalizedChart.flat_middle_window {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q)
    (hh₁ : lastWordCayleyCoordinate N.center 0 < 1 / 2)
    (hEarly : let s := Q.x 0 / N.scale - N.center
      let u := lastWordCayleyCoordinate N.center (Q.p 0 / N.scale)
      let v := lastWordCayleyCoordinate N.center (Q.p 1 / N.scale)
      s ^ 2 - (u + v) * s + 2 * (1 + u * v) < 0 ∧ 2 * u < s) :
    let h := lastWordCayleyCoordinate N.center 0
    let v := lastWordFlatPole N.center (Q.p 1 / N.scale)
    4 / 3 < v ∧ 16 / 9 < h + v := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let u (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
  let q (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
  let s := Q.x 0 / N.scale - A
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hA : A = directPhysicalEndpoint h := directLast_endpoint_readout _
  have hp (i : Fin 3) : 0 < Q.p i / N.scale :=
    div_pos (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))) N.scale_pos
  have hGeom (i : Fin 3) : h < u i ∧ 0 < q i ∧ q i < h⁻¹ ∧ q i = directCayley h (u i) :=
    let g := directLast_flat_pole_geometry (A := A) (hp i)
    ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1⟩
  have hu := (hGeom 0).1
  have huv : u 0 < u 1 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right (Q.p_order (by decide : (0 : Fin 3) < 1)) N.scale_pos)
  obtain ⟨hS, hS'⟩ := hEarly
  change s ^ 2 - (u 0 + u 1) * s + 2 * (1 + u 0 * u 1) < 0 at hS
  change 2 * u 0 < s at hS'
  change 4 / 3 < q 1 ∧ 16 / 9 < h + q 1
  rw [(hGeom 1).2.2.2]
  by_cases hh₀ : h ≤ 4 / 9
  · exact directLast_small_middle_window hh hh₀ hu huv hS
  have hHead := N.flat_first_height
  change lastWordFlatFrequency A (Q.x 0 / N.scale) < directLastFirstHeight (q 0) (q 1) (q 2) at hHead
  rw [directLast_flat_relative (div_pos (Q.x_pos 0) N.scale_pos)] at hHead
  change directLastRelativeFrequency A s < _ at hHead
  rw [hA, (hGeom 0).2.2.2, (hGeom 1).2.2.2] at hHead
  exact directLast_medium_middle_window (lt_of_not_ge hh₀) hh₁ hu huv (hGeom 2).2.1
    (hGeom 2).2.2.1 hS hS' hHead

end SPR.N7
