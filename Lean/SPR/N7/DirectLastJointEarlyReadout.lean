import SPR.N7.DirectLastEarlyQuadratic
import SPR.N7.DirectLastCayleyReadouts

/-!
# The two original early contacts on the large-center branch

The same ordinary width controls the joint residual factors at both
early contacts. Their signed ratios give the genuine quadratic
window before changing to flat frequencies.
-/

namespace SPR.N7

open SPR.General

/-- On the large center branch the original three residual factors
do not exceed the cube of the actual positive contact parameter. -/
theorem directLast_joint_early_bound {A q r σ δ : ℝ}
    (hA : 0 < A) (hA₂ : 4 < 3 * A ^ 2)
    (hq : 1 < q) (hr : 0 < r) (hδ : 0 < δ) (hδ₁ : δ < 1) (hdisc : σ ^ 2 < 4 * δ)
    (hW₂ : (1 - δ) * σ = δ * (r⁻¹ - r - 3 * A))
    (hW₁ : 0 ≤ (1 + δ) ^ 2 - σ ^ 2 - δ * ((r⁻¹ - r) ^ 2 -
      3 * A * (r⁻¹ - r) + 3 * A ^ 2)) :
    directCayley r q * ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) ≤ q ^ 3 := by
  have hq₀ := zero_lt_one.trans hq
  have hDen := directResidual_early_den_pos hδ hdisc q
  have ht : 0 < q - q⁻¹ := sub_pos.mpr (((inv_lt_one₀ hq₀).mpr hq).trans hq)
  have hT := directLast_joint_deficit hq₀ hr hDen
  change 1 - directCayley r q * ((q ^ 2 + σ * q + δ) /
    (1 - σ * q + δ * q ^ 2)) / q ^ 3 = _ at hT
  have hR : 0 ≤ δ * r * (q - q⁻¹) ^ 2 + (δ - σ * r) * (q - q⁻¹) +
      r * (1 + δ) - σ := by
    by_cases hσ : σ ≤ 0
    · have hσr := mul_nonpos_of_nonpos_of_nonneg hσ hr.le
      have h₁ := mul_nonneg (sub_nonneg.mpr (hσr.trans hδ.le)) ht.le
      have h₂ := mul_nonneg (mul_nonneg hδ.le hr.le) (sq_nonneg (q - q⁻¹))
      nlinarith only [hσ, h₁, h₂, mul_pos hr (add_pos zero_lt_one hδ)]
    have hσ₀ := lt_of_not_ge hσ
    have hrX : r ^ 2 + (r⁻¹ - r) * r = 1 := by
      rw [sub_mul, inv_mul_cancel₀ hr.ne']
      ring
    obtain ⟨hσ', hδr⟩ := directLast_large_center_joint_coeff hr hA hA₂ hδ hδ₁ hσ₀ hrX hW₂ hW₁
    have h₁ := mul_nonneg hδr ht.le
    have h₂ := mul_nonneg (mul_nonneg hδ.le hr.le) (sq_nonneg (q - q⁻¹))
    linarith only [hσ', h₁, h₂]
  have hh : 0 ≤ 1 - directCayley r q * ((q ^ 2 + σ * q + δ) /
      (1 - σ * q + δ * q ^ 2)) / q ^ 3 := by
    rw [hT]
    exact div_nonneg (mul_nonneg (add_pos hq₀ (inv_pos.mpr hq₀)).le hR) (by positivity)
  exact (div_le_one (pow_pos hq₀ 3)).mp (sub_nonneg.mp hh)

/-- Both original early squared roots lie in the same strict
quadratic interval once the actual residual center exceeds the cutoff. -/
theorem DirectLastCayleyData.early_quadratic_of_large_center
    {K : Box 7} {b : Polynomial ℝ} {Q : DirectLastSpectra K b}
    {N : DirectLastNormalizedChart Q} (D : DirectLastCayleyData N)
    (hA₂ : 4 < 3 * N.center ^ 2) :
    let x (i : Fin 7) := Q.x i / N.scale - N.center
    let u (i : Fin 3) := lastWordCayleyCoordinate N.center (Q.p i / N.scale)
    ∀ i : Fin 2, let j : Fin 7 := ⟨i.val, i.isLt.trans (by decide : 2 < 7)⟩
      (x j) ^ 2 - (u 0 + u 1) * x j + 2 * (1 + u 0 * u 1) < 0 ∧ 2 * u 0 < x j := by
  let u (i : Fin 3) := lastWordCayleyCoordinate N.center (Q.p i / N.scale)
  let x (i : Fin 7) := Q.x i / N.scale
  let r := lastWordCayleyCoordinate N.center (-D.T)
  let z (i : Fin 7) := lastWordCayleyCoordinate N.center (x i)
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hr : 0 < r := lastWordCayleyCoordinate_pos _ _
  have hru : r < u 0 := lastWordCayleyCoordinate_strictMono N.center
    ((neg_lt_zero.mpr D.T_pos).trans (div_pos Q.p_pos N.scale_pos))
  have hvw : u 1 < u 2 := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right (Q.p_order (by decide : (1 : Fin 3) < 2)) N.scale_pos)
  obtain ⟨hδ₁, hq₁, _⟩ := D.root_bounds
  let M := (1 + N.amp) ^ 2 * u 0 * u 1 * u 2 * r
  have hM : 0 < M := by
    unfold M
    exact mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one N.amp_pos))
      (hu 0)) (hu 1)) (hu 2)) hr
  obtain ⟨hW₂, hW₁⟩ := directResidual_ordinary_readouts hM D.width N.width_quadratic (N.width_nonneg 1)
  dsimp only
  intro i
  let j : Fin 7 := ⟨i.val, i.isLt.trans (by decide : 2 < 7)⟩
  have hj : j ≤ 1 := by fin_cases i <;> decide
  have hz₁ : 1 < z j := hq₁.trans_le ((lastWordCayleyCoordinate_strictMono _).monotone
    (div_le_div_of_nonneg_right (Q.x_order.monotone (Fin.zero_le j)) N.scale_pos.le))
  have huz : u 0 < z j := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right (Q.p_first.trans_le (Q.x_order.monotone (Fin.zero_le j))) N.scale_pos)
  have hzv : z j < u 1 := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right ((Q.x_order.monotone hj).trans_lt Q.first_p) N.scale_pos)
  have hZ : lastWordCayleyFrequency N.center (z j) = x j := lastWordCayleyFrequency_coordinate _ _
  have hZero : (lastWordCayleyFrequency N.center (z j) - x 0) *
      (lastWordCayleyFrequency N.center (z j) - x 1) *
      (lastWordCayleyFrequency N.center (z j) - x 6) = 0 := by
    rw [hZ]
    fin_cases i <;> simp [j]
  have he := directResidual_factor_ratio N.amp_pos (zero_lt_one.trans hz₁)
    (hu 0) (hu 1) (hu 2) hr D.δ_pos D.discriminant D.factor true (by simpa only [if_true] using hZero)
  have hR : 0 < (z j ^ 2 + D.σ * z j + D.δ) / (1 - D.σ * z j + D.δ * z j ^ 2) :=
    div_pos (by nlinarith only [D.discriminant, sq_nonneg (2 * z j + D.σ)])
      (directResidual_early_den_pos D.δ_pos D.discriminant (z j))
  have h := directLast_early_quadratic_of_joint_bound hz₁ hr.le hru huz hzv hvw hR
    (directLast_joint_early_bound N.center_pos hA₂ hz₁ hr D.δ_pos hδ₁ D.discriminant hW₂ hW₁)
    (by simpa only [if_true, neg_mul_neg] using he)
  have ht : z j - (z j)⁻¹ = x j - N.center := by unfold lastWordCayleyFrequency at hZ; linarith only [hZ]
  rw [ht] at h
  exact h

end SPR.N7
