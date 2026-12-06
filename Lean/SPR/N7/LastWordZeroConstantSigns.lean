import SPR.N7.LastWordZeroConstantFactor

/-!
# Sign and degree readings from the same ordinary zero-constant width

The residual numerator and denominator have positive product at
every positive physical frequency. The numerator keeps the sign
of its monic top term, hence the other sheet has the same strict sign.
-/

namespace SPR.N7

open Polynomial Set

/-- The leading cubic coefficient of the repaired width is the
exact constant coefficient of the remaining two sheet factors. -/
theorem directResidualWidthShape_top (A z δ σ : ℝ) :
    (directResidualWidthShape A z δ σ).coeff 3 = δ := by
  let F : ℝ[X] := X + C (z - A)
  let G : ℝ[X] := C δ * (X - C A) ^ 2 + C (σ * (δ - 1)) * (X - C A) +
      C ((1 + δ) ^ 2 - σ ^ 2)
  have hF : F.natDegree ≤ 1 := by unfold F; compute_degree
  have hG : G.natDegree ≤ 2 := by unfold G; compute_degree
  change (F * G).coeff (1 + 2) = δ
  rw [coeff_mul_add_eq_of_natDegree_le hF hG]
  have he : G = C δ * X ^ 2 + C (σ * (δ - 1) - 2 * δ * A) * X +
      C (δ * A ^ 2 - σ * (δ - 1) * A + ((1 + δ) ^ 2 - σ ^ 2)) := by
    unfold G
    simp only [map_add, map_sub, map_mul, map_pow, map_one]
    norm_num only [map_ofNat]
    ring
  rw [he]
  simp only [F, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- The same normalized width gives the sign of the residual product
and the first two ordinary coefficient restrictions, including a zero top. -/
theorem LastWordZeroConstantFactor.ordinary_readings {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {N : LastWordZeroConstantChart p x} (D : LastWordZeroConstantFactor N)
    (hW : ∀ t > 0, 0 < N.width.eval t) :
    let h := lastWordCayleyCoordinate N.center 0
    0 ≤ D.δ ∧ 2 * D.δ * N.center ≤ D.σ * (D.δ - 1) ∧
      ∀ q > h, 0 < (q ^ 2 + D.σ * q + D.δ) * (1 - D.σ * q + D.δ * q ^ 2) := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let u := fun i ↦ lastWordCayleyCoordinate A (p i / N.scale)
  let μ := (1 + N.amp) ^ 2 * u 0 * u 1 * u 2 * h
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hμ : 0 < μ := mul_pos (mul_pos (mul_pos (mul_pos (by positivity [N.amp_pos])
      (hu 0)) (hu 1)) (hu 2)) hh
  have he := D.width
  change N.width = C μ * directResidualWidthShape A A D.δ D.σ at he
  have htop := N.width_nonneg 3
  rw [he, coeff_C_mul, directResidualWidthShape_top] at htop
  have hδ := nonneg_of_mul_nonneg_right htop hμ
  have h₂ := N.width_nonneg 2
  rw [he, coeff_C_mul, (directResidualWidthShape_coeff A A D.δ D.σ).1] at h₂
  have hs := nonneg_of_mul_nonneg_right h₂ hμ
  refine ⟨hδ, by linarith only [hs], ?_⟩
  intro q hq
  have hq₀ := hh.trans hq
  let t := lastWordCayleyFrequency A q
  have ht : 0 < t := by
    have hpos := (lastWordCayleyFrequency_strictMono A) hh hq₀ hq
    rwa [lastWordCayleyFrequency_coordinate] at hpos
  have h := hW t ht
  rw [he] at h
  simp only [eval_mul, eval_C, directResidualWidthShape, eval_add, eval_sub,
    eval_X, eval_pow, sub_self, add_zero] at h
  have hD : 0 < D.δ * (t - A) ^ 2 + D.σ * (D.δ - 1) * (t - A) +
      ((1 + D.δ) ^ 2 - D.σ ^ 2) :=
    pos_of_mul_pos_right (pos_of_mul_pos_right h hμ.le) ht.le
  have hQ := lastWordCayley_quadratic_pair hq₀.ne' D.σ D.δ
  rw [show q - q⁻¹ = t - A by unfold t lastWordCayleyFrequency; ring] at hQ
  have hp : q ^ 2 * ((-q⁻¹) ^ 2 + D.σ * (-q⁻¹) + D.δ) =
      1 - D.σ * q + D.δ * q ^ 2 := by
    field_simp [hq₀.ne']
    ring
  rw [← hp]
  have hQ' := congrArg (fun z : ℝ ↦ q ^ 2 * z) hQ
  nlinarith only [hQ', mul_pos (sq_pos_of_pos hq₀) hD]

/-- A monic quadratic whose two paired sheets have positive product has
positive numerator and denominator throughout the true open half-line. -/
theorem zeroConstant_residual_products_pos {h s d : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
    (hp : ∀ q > h, 0 < (q ^ 2 + s * q + d) * (1 - s * q + d * q ^ 2)) {q : ℝ}
    (hq : h < q) : 0 < q ^ 2 + s * q + d ∧ 0 < 1 - s * q + d * q ^ 2 := by
  let P (x : ℝ) := x ^ 2 + s * x + d
  let Q := q + |s| + 1
  have hq₀ := hh.trans hq
  have hqQ : q ≤ Q := by linarith only [abs_nonneg s]
  have hQP : 0 < P Q := by
    have hQQ : 0 < Q := hq₀.trans_le hqQ
    have hsum : 0 < Q + s := by dsimp [Q]; linarith only [hq₀, neg_abs_le s]
    unfold P
    nlinarith only [mul_pos hQQ hsum, hd]
  have hPx : 0 < P q := by
    by_contra! hnot
    have hc : Continuous P := by unfold P; fun_prop
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc hqQ hc.continuousOn ⟨hnot, hQP.le⟩
    have hn := hp a (hq.trans_le ha.1)
    change 0 < P a * _ at hn
    rw [he, zero_mul] at hn
    exact hn.false
  exact ⟨hPx, pos_of_mul_pos_right (hp q hq) hPx.le⟩

/-- The ordinary width alone bounds both residual factors in the small
branch. The true zero endpoints of the coefficients are allowed. -/
theorem zeroConstant_small_pair_le_sq {A s d q : ℝ}
    (hA : 0 < A) (hd : 0 ≤ d) (hd₁ : d < 1) (hs : 2 * d * A ≤ s * (d - 1))
    (hq : 0 < q) (ht : -A < q - q⁻¹) (hD : 0 < 1 - s * q + d * q ^ 2) :
    (q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2) ≤ q ^ 2 := by
  have hs₀ : s ≤ 0 := by
    have hh := (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd) hA.le).trans hs
    exact nonpos_of_mul_nonneg_left hh (sub_neg.mpr hd₁)
  have hscale := mul_le_mul_of_nonneg_left ht.le hd
  have hbound : d * A ≤ -s := by
    have hh := mul_nonneg (neg_nonneg.mpr hs₀) (add_nonneg zero_le_one hd)
    nlinarith only [hs, hh]
  have hbase : 0 ≤ d * (q - q⁻¹) - s := by linarith only [hscale, hbound]
  have hz := mul_nonneg (mul_nonneg hq.le (add_nonneg (sq_nonneg q) zero_le_one)) hbase
  apply (div_le_iff₀ hD).mpr
  have hclear : q * (d * (q - q⁻¹) - s) = d * (q ^ 2 - 1) - s * q := by
    field_simp [hq.ne']
  have hm : 0 ≤ (q ^ 2 + 1) * (d * (q ^ 2 - 1) - s * q) := by
    rw [← hclear]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hz
  linear_combination hm

end SPR.N7
