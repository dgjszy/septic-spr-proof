import SPR.N7.DirectLastAffineHead
import SPR.N7.DirectLastEarlyQuadratic
import SPR.N7.DirectLastFlatHeadGeometry
import SPR.N7.DirectLastHighOriginBounds

/-!
# The exact early contact on the affine ordinary width

The two zero residual roots are retained in the same Cayley sheet
ratio. Their joint factor, even when the last residual root is zero,
already satisfies the early upper bound without any tilt estimate.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- All five signed ratios of the affine residual factorization. -/
structure DirectLastAffineData {K : Box 7} {b : ℝ[X]} {Q : DirectLastSpectra K b}
    (N : DirectLastNormalizedChart Q) where
  r : ℝ
  nonneg : 0 ≤ r
  before_origin : r < lastWordCayleyCoordinate N.center 0
  ratio :
    let p (i : Fin 3) := lastWordCayleyCoordinate N.center (Q.p i / N.scale)
    let x (i : Fin 7) := Q.x i / N.scale
    ∀ (q : ℝ), 0 < q → ∀ (ε : Bool),
      (let t := lastWordCayleyFrequency N.center q
       if ε then (t - x 0) * (t - x 1) * (t - x 6) = 0 else (t - x 4) * (t - x 5) = 0) →
      directCayley r q * directCayley (p 0) q * q ^ 2 *
        (directCayley (p 1) q * directCayley (p 2) q) = if ε then 1 else -1

/-- The actual affine ordinary width gives this exact signed factorization. -/
theorem DirectLastNormalizedChart.affine_data {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q)
    (hz : N.width.coeff 3 = 0) : Nonempty (DirectLastAffineData N) := by
  obtain ⟨_, r, hr, hF⟩ := N.affine_factors hz
  let u (i : Fin 3) := lastWordCayleyCoordinate N.center (Q.p i / N.scale)
  let x (i : Fin 7) := Q.x i / N.scale
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hF' : lastWordCayleySextic N.center (x 0) (x 1) (x 4) (x 5) (x 6) 1 =
      C (-(1 + 1)) * ((X - C (u 0)) * (X - C (u 1)) * (X - C (u 2))) *
        ((X - C r) * lastWordCayleyQuadratic 0 0) := by
    rw [show lastWordCayleyQuadratic 0 0 = (X ^ 2 : ℝ[X]) by simp [lastWordCayleyQuadratic],
      mul_comm (X - C r) (X ^ 2), show -(1 + 1 : ℝ) = -2 by norm_num]
    exact hF
  refine ⟨⟨r, hr.1, hr.2, ?_⟩⟩
  dsimp only
  intro q hq ε h
  have he := lastWord_factor_ratio_of_den_ne_nonnegative (k := 1) (σ := 0) (δ := 0)
    zero_lt_one hq (hu 0) (hu 1) (hu 2) hr.1 (by norm_num) hF' ε h
  simpa only [zero_mul, add_zero, sub_zero, div_one] using he

/-- At the first contact the true affine reading already gives
the entire strict quadratic window used for the cubic branch. -/
theorem DirectLastAffineData.first_quadratic {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q} (D : DirectLastAffineData N) :
    let s := Q.x 0 / N.scale - N.center
    let u := lastWordCayleyCoordinate N.center (Q.p 0 / N.scale)
    let v := lastWordCayleyCoordinate N.center (Q.p 1 / N.scale)
    s ^ 2 - (u + v) * s + 2 * (1 + u * v) < 0 ∧ 2 * u < s := by
  let x := Q.x 0 / N.scale
  let q := lastWordCayleyCoordinate N.center x
  let u (i : Fin 3) := lastWordCayleyCoordinate N.center (Q.p i / N.scale)
  have huq : u 0 < q := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right Q.p_first N.scale_pos)
  have hqv : q < u 1 := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right ((Q.x_order (by decide : (0 : Fin 7) < 1)).trans Q.first_p) N.scale_pos)
  have hvw : u 1 < u 2 := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right (Q.p_order (by decide : (1 : Fin 3) < 2)) N.scale_pos)
  have hru : D.r < u 0 := D.before_origin.trans
    (lastWordCayleyCoordinate_strictMono N.center (div_pos Q.p_pos N.scale_pos))
  have hq₀ : 0 < q := lastWordCayleyCoordinate_pos _ _
  have hRead : lastWordCayleyFrequency N.center q = x := lastWordCayleyFrequency_coordinate _ _
  have hZero : (lastWordCayleyFrequency N.center q - Q.x 0 / N.scale) *
      (lastWordCayleyFrequency N.center q - Q.x 1 / N.scale) *
      (lastWordCayleyFrequency N.center q - Q.x 6 / N.scale) = 0 := by
    rw [hRead]
    change (x - x) * _ * _ = 0
    rw [sub_self, zero_mul, zero_mul]
  have hEq := D.ratio q hq₀ true (by simpa only [if_true] using hZero)
  have he : directCayley D.r q * directCayley (u 0) q * q ^ 2 *
      ((-directCayley (u 1) q) * (-directCayley (u 2) q)) = 1 := by
    simpa only [if_true, neg_mul_neg] using hEq
  have hq := directLast_affine_first_contact_gt_one D.nonneg hru huq hqv hvw he
  have hBound : directCayley D.r q ≤ q := by
    have h := directCayley_antitone_parameter le_rfl D.nonneg hq₀
    simpa only [directCayley, sub_zero, zero_mul, add_zero, div_one] using h
  have h := directLast_early_quadratic_of_joint_bound hq D.nonneg hru huq hqv hvw
    (sq_pos_of_pos hq₀) (by
      have h := mul_le_mul_of_nonneg_right hBound (sq_nonneg q)
      nlinarith only [h]) he
  have hRel : q - q⁻¹ = x - N.center := by
    unfold lastWordCayleyFrequency at hRead
    linarith only [hRead]
  rw [hRel] at h
  exact h

/-- For affine width the early discriminant on the genuine small
product interval gives the first-pole cap directly. -/
theorem DirectLastAffineData.first_pole_lt_one {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q} (D : DirectLastAffineData N)
    (hP : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
      lastWordCayleyCoordinate N.center (Q.p 1 / N.scale) < 13 / 2) :
    lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) < 1 := by
  let u := lastWordCayleyCoordinate N.center (Q.p 0 / N.scale)
  let v := lastWordCayleyCoordinate N.center (Q.p 1 / N.scale)
  have hu : 0 < u := lastWordCayleyCoordinate_pos _ _
  have huv : u < v := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right (Q.p_order (by decide : (0 : Fin 3) < 1)) N.scale_pos)
  have hv := hu.trans huv
  obtain ⟨hD, h3⟩ := directLast_early_discriminant hu huv D.first_quadratic.1
  change u < 1
  by_contra! hU
  have hv₁ : v < 13 / 2 := by
    have h := mul_le_mul_of_nonneg_right hU hv.le
    linarith only [h, hP]
  have h₁ := mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ 6 * v - u - 1 by linarith only [h3, hU])
  have h₂ := mul_nonneg (sub_nonneg.mpr hv₁.le)
    (show 0 ≤ v + (13 / 2 : ℝ) - 6 by linarith only [hv])
  nlinarith only [hD, h₁, h₂]

end SPR.N7
