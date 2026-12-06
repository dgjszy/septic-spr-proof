import SPR.N7.DirectLastAffineFlatResidual
import SPR.N7.DirectLastHalfOriginReadout
import SPR.N7.DirectLastAffineRatioData

/-!
# The complete affine data for the shared small-product payment

The original first-height cap excludes high origins using the exact
affine early ratio. The same two real late contacts become a filled
quadratic with its actual decreasing residual.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The high-origin height cap conflicts with the affine first root. -/
theorem DirectLastAffineData.origin_square_lt_third {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q} (D : DirectLastAffineData N)
    (hP : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
      lastWordCayleyCoordinate N.center (Q.p 1 / N.scale) < 13 / 2) :
    (lastWordCayleyCoordinate N.center 0) ^ 2 < 1 / 3 := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let p (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
  let u (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
  let s := Q.x 0 / N.scale - A
  change h ^ 2 < 1 / 3
  by_contra! hh₂
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hh₁ : h < 1 := directLast_origin_lt_one N.center_pos
  have hA : A = directPhysicalEndpoint h := directLast_endpoint_readout _
  have hAh : A * h = 1 - h ^ 2 := by
    rw [hA]
    unfold directPhysicalEndpoint
    rw [sub_mul, inv_mul_cancel₀ hh.ne', pow_two]
  have hp (i : Fin 3) : 0 < Q.p i / N.scale :=
    div_pos (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))) N.scale_pos
  have hG (i : Fin 3) : h < p i ∧ 0 < u i ∧ u i < h⁻¹ ∧ u i = directCayley h (p i) :=
    let g := directLast_flat_pole_geometry (A := A) (hp i)
    ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1⟩
  have hpOrd : StrictMono p := fun _ _ hi ↦ lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right (Q.p_order hi) N.scale_pos)
  have hpu := hpOrd (by decide : (0 : Fin 3) < 1)
  have hpv := hpOrd (by decide : (1 : Fin 3) < 2)
  have hEarly : 2 * p 0 < s := D.first_quadratic.2
  have hs := (mul_pos (by norm_num : (0 : ℝ) < 2) (hh.trans (hG 0).1)).trans hEarly
  obtain ⟨_, hAl, _, hAu⟩ := directLast_high_origin_range hh hh₂ N.center_pos hAh
    (hG 0).1 hpu hpv hP N.cayley_late_fee
  have hF := N.flat_first_height
  change lastWordFlatFrequency A (Q.x 0 / N.scale) < directLastFirstHeight (u 0) (u 1) (u 2) at hF
  rw [directLast_flat_relative (div_pos (Q.x_pos 0) N.scale_pos),
    (hG 0).2.2.2, (hG 1).2.2.2] at hF
  have hCap := (directLast_high_origin_frequency_cap hh hh₁ hh₂ hA hAl hAu (hG 0).1
    (D.first_pole_lt_one hP).le hpu (hG 2).2.1 (hG 2).2.2.1.le hP.le hs hF).1
  have hL : 9 / 20 < h := by
    apply (sq_lt_sq₀ (by norm_num) hh.le).mp
    nlinarith only [hh₂]
  linarith only [hCap, hEarly, hL, (hG 0).1]

/-- Both true late roots are read using the same frozen affine
residual, whose monotonicity supplies the second inequality. -/
theorem DirectLastAffineData.flat_filled_roots {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q} (D : DirectLastAffineData N) :
    let u (i : Fin 3) := lastWordFlatPole N.center (Q.p i / N.scale)
    let t (i : Fin 7) := lastWordFlatFrequency N.center (Q.x i / N.scale)
    ∃ g > 0, directFilledQuadratic (u 0) (u 1) (u 2) g (t 4) = 0 ∧
      directFilledQuadratic (u 0) (u 1) (u 2) g (t 5) ≤ 0 := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let b := directAffineFlatSums h (directPhysicalRoot h D.r)
  let g := directResidualG b.1 b.2.1 b.2.2
  let u (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
  let t (i : Fin 7) := lastWordFlatFrequency A (Q.x i / N.scale)
  let q (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
  let a (i : Fin 7) := lastWordCayleyCoordinate A (Q.x i / N.scale)
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hq₀ (i : Fin 3) : 0 < Q.p i / N.scale :=
    div_pos (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))) N.scale_pos
  have ha₀ (i : Fin 7) : 0 < Q.x i / N.scale := div_pos (Q.x_pos i) N.scale_pos
  have hq (i : Fin 3) : h < q i := lastWordCayleyCoordinate_strictMono A (hq₀ i)
  have ha (i : Fin 7) : h < a i := lastWordCayleyCoordinate_strictMono A (ha₀ i)
  have hU (i : Fin 3) : u i = directFlatParameter h (q i) :=
    lastWordFlat_pole_at_physical (hq₀ i)
  have hA (i : Fin 7) :
      t i = directFlatParameter h (a i) - (directFlatParameter h (a i))⁻¹ := by
    have he := lastWordCayleyFrequency_coordinate 0 (t i)
    change lastWordCayleyFrequency 0 (lastWordFlatPole A (Q.x i / N.scale)) = t i at he
    rw [lastWordFlat_pole_at_physical (ha₀ i), lastWordCayleyFrequency, zero_add] at he
    exact he.symm
  have hCut (i : Fin 7) : t i < A := lastWordFlatFrequency_lt (ha₀ i)
  have hOrd : t 4 < t 5 := lastWordFlatFrequency_strictMonoOn A (ha₀ 4) (ha₀ 5)
    (div_lt_div_of_pos_right (Q.x_order (by decide : (4 : Fin 7) < 5)) N.scale_pos)
  have hLate (i : Fin 2) :
      let j : Fin 7 := ⟨4 + i.val, by omega⟩
      directFilledQuadratic (u 0) (u 1) (u 2) (g (t j)) (t j) = 0 := by
    dsimp only
    let j : Fin 7 := ⟨4 + i.val, by omega⟩
    have hz : (lastWordCayleyFrequency A (a j) - Q.x 4 / N.scale) *
        (lastWordCayleyFrequency A (a j) - Q.x 5 / N.scale) = 0 := by
      rw [show lastWordCayleyFrequency A (a j) = Q.x j / N.scale
        from lastWordCayleyFrequency_coordinate _ _]
      fin_cases i <;> simp [j]
    have hratio := D.ratio (a j) (lastWordCayleyCoordinate_pos _ _) false
      (by simpa only [Bool.false_eq_true, if_false] using hz)
    change directFilledQuadratic (u 0) (u 1) (u 2) (g (t j)) (t j) = 0
    rw [hU 0, hU 1, hU 2, hA j]
    exact directAffine_flat_late_zero hh D.nonneg D.before_origin
      (hq 0) (hq 1) (hq 2) (ha j) (by simpa only [Bool.false_eq_true, if_false] using hratio)
  have hR : 0 < directPhysicalRoot h D.r :=
    div_pos (sub_pos.mpr D.before_origin) (by positivity [D.nonneg])
  obtain ⟨hgOrd, hg⟩ := directAffine_flat_decreasing hh hR
  have hCut' := directLast_endpoint_readout A
  have hCut₄ : t 4 ≤ directPhysicalEndpoint h := hCut'.symm ▸ (hCut 4).le
  have hCut₅ : t 5 ≤ directPhysicalEndpoint h := hCut'.symm ▸ (hCut 5).le
  have hPast : t 5 < u 2 - (u 2)⁻¹ := by
    have he := (directLast_flat_pole_geometry (A := A) (hq₀ 2)).2.2.2.2
    rw [← he]
    exact lastWordFlatFrequency_strictMonoOn A (ha₀ 5) (hq₀ 2)
      (div_lt_div_of_pos_right Q.second_p N.scale_pos)
  have hPos (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hD : directFilledQuadratic (u 0) (u 1) (u 2) (g (t 4)) (t 4) = 0 := hLate 0
  have hE : directFilledQuadratic (u 0) (u 1) (u 2) (g (t 5)) (t 5) = 0 := hLate 1
  exact ⟨g (t 4), hg (t 4) hCut₄, hD, lastWord_filled_quadratic_nonpos
    (d := t 4) (hPos 0) (hPos 1) (hPos 2) hPast (hgOrd hCut₄ hCut₅ hOrd).le hE⟩

end SPR.N7
