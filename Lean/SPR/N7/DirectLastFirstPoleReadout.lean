import SPR.N7.DirectLastFirstPoleBound
import SPR.N7.DirectLastCayleyReadouts

/-!
# The first-pole bound uses the original cubic source

The ordinary missing quadratic term, the signed first-row equality
and the true late price all use the same original normalized chart.
They verify the hypotheses of the strict first-pole cutoff.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- On the actual small-product cubic width the first reference
parameter is strictly below one. -/
theorem DirectLastCayleyData.first_pole_lt_one {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q}
    (D : DirectLastCayleyData N)
    (hP : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
      lastWordCayleyCoordinate N.center (Q.p 1 / N.scale) < 13 / 2) :
    lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) < 1 := by
  let A := N.center
  let r := lastWordCayleyCoordinate A (-D.T)
  let h := lastWordCayleyCoordinate A 0
  let u (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
  let q := lastWordCayleyCoordinate A (Q.x 0 / N.scale)
  let M := (1 + N.amp) ^ 2 * u 0 * u 1 * u 2 * r
  have hr : 0 < r := lastWordCayleyCoordinate_pos _ _
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hrh : r < h := lastWordCayleyCoordinate_strictMono A (neg_lt_zero.mpr D.T_pos)
  have hh₀ : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hh : h < 1 := by
    have hc := lastWordCayleyFrequency_coordinate A 0
    change A + h - h⁻¹ = 0 at hc
    by_contra! h'
    have hm := (inv_le_one₀ hh₀).mpr h'
    linarith only [hc, hm, N.center_pos, h']
  have hru : r < u 0 := hrh.trans (lastWordCayleyCoordinate_strictMono A (div_pos Q.p_pos N.scale_pos))
  have huq : u 0 < q := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right Q.p_first N.scale_pos)
  have hqv : q < u 1 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right ((Q.x_order (by decide : (0 : Fin 7) < 1)).trans Q.first_p) N.scale_pos)
  have hvw : u 1 < u 2 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right (Q.p_order (by decide : (1 : Fin 3) < 2)) N.scale_pos)
  have hM : 0 < M := by
    unfold M
    exact mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one N.amp_pos))
      (hu 0)) (hu 1)) (hu 2)) hr
  obtain ⟨hW₂, hW₁⟩ := directResidual_ordinary_readouts hM D.width N.width_quadratic (N.width_nonneg 1)
  obtain ⟨hδ₁, hq₁, _⟩ := D.root_bounds
  have hProduct := (lastWordCayley_conjugate_root_product N.amp_pos
    (directResidual_factor_constant D.factor)).2
  have hroot : r * D.δ * (u 0 * u 1 * u 2) < 1 := by
    nlinarith only [hProduct]
  have hqRead : lastWordCayleyFrequency A q = Q.x 0 / N.scale := lastWordCayleyFrequency_coordinate _ _
  have hZero : (lastWordCayleyFrequency A q - Q.x 0 / N.scale) *
      (lastWordCayleyFrequency A q - Q.x 1 / N.scale) *
      (lastWordCayleyFrequency A q - Q.x 6 / N.scale) = 0 := by
    rw [hqRead, sub_self, zero_mul, zero_mul]
  have hE := directResidual_factor_ratio N.amp_pos (zero_lt_one.trans hq₁)
    (hu 0) (hu 1) (hu 2) hr D.δ_pos D.discriminant D.factor true
    (by simpa only [if_true] using hZero)
  apply directLast_first_pole_lt_one N.center_pos hr (hrh.trans hh) D.δ_pos hδ₁ hru huq hqv hvw
    hq₁ D.discriminant hP hroot N.cayley_late_fee hW₂ hW₁
  simpa only [if_true, neg_mul_neg] using hE

end SPR.N7
