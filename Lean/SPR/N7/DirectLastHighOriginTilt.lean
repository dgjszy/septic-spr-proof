import SPR.N7.DirectLastHighOriginCoefficients

/-!
# The high-origin early deficit and its exceptional positive tilt

The exact three residual factors usually cost at most the cube of
the early parameter. A larger tilt is possible only at a smaller
center, where the same width coefficients give a strict gain cap.
-/

namespace SPR.N7

/-- The high-origin coefficients bound the exceptional tilt. -/
theorem directLast_high_origin_tilt {h A r d σ : ℝ}
    (hh : 0 < h) (hA : 0 < A) (hr : 0 < r) (hr₁ : r < 1) (hd : 0 < d) (hd₁ : d < 1 / 2)
    (hFee : 16 * h * (r * d) < A ^ 2)
    (hσ : r * (1 + d) < σ)
    (hW₂ : (1 - d) * σ = d * (r⁻¹ - r - 3 * A))
    (hW₁ : 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * ((r⁻¹ - r) ^ 2 -
      3 * A * (r⁻¹ - r) + 3 * A ^ 2)) :
    A < 1 ∧ (σ - r * (1 + d)) * h < 3 / 32 := by
  let X := r⁻¹ - r
  let θ := σ / (1 + d)
  have hdSum : 0 < 1 + d := by positivity
  have hθ : r < θ := (lt_div_iff₀ hdSum).mpr hσ
  have hθ₀ := hr.trans hθ
  have hσ₀ := (mul_pos hr hdSum).trans hσ
  have hDm : 0 < 1 - d := by linarith only [hd₁]
  have hrX : r ^ 2 + X * r = 1 := by unfold X; rw [sub_mul, inv_mul_cancel₀ hr.ne']; ring
  have hX : 0 < X := by
    have h := mul_pos hDm hσ₀
    change (1 - d) * σ = d * (X - 3 * A) at hW₂
    rw [hW₂] at h
    linarith only [show 0 < X - 3 * A from pos_of_mul_pos_right h hd.le, hA]
  let G := 2 * (1 + d) * (1 - r ^ 2) - 3 * A ^ 2
  let B := θ + r + (1 - d) / (1 + d) * X
  let e := σ - r * (1 + d)
  have hT := directLast_theta_bound hd.le hrX hW₂ hW₁
  change (θ - r) * B ≤ d / (1 + d) ^ 2 * G at hT
  have hB : 0 < B := by unfold B; positivity
  have he : 0 < e := sub_pos.mpr hσ
  have hG : 0 < G :=
    pos_of_mul_pos_right ((mul_pos (sub_pos.mpr hθ) hB).trans_le hT)
      (by positivity : 0 ≤ d / (1 + d) ^ 2)
  have hrS : 0 < 1 - r ^ 2 := by
    have h : r ^ 2 < (1 : ℝ) := by
      simpa only [one_pow] using (sq_lt_sq₀ hr.le zero_le_one).mpr hr₁
    linarith only [h]
  have hG' : G ≤ 3 * (1 - A ^ 2) * (1 - r ^ 2) := by
    unfold G
    nlinarith only [mul_nonneg (show 0 ≤ 1 - 2 * d by linarith only [hd₁]) hrS.le,
      mul_nonneg (sq_nonneg A) (sq_nonneg r)]
  have hAt : 0 < 1 - A ^ 2 := pos_of_mul_pos_left (hG.trans_le hG') hrS.le |> fun h =>
    by linarith only [h]
  have hA₁ : A < 1 := (sq_lt_sq₀ hA.le zero_le_one).mp
    (by nlinarith only [hAt])
  have hθe : θ - r = e / (1 + d) := by
    unfold θ e
    field_simp [hdSum.ne'] <;> ring
  have hRead : B * (1 + d) * r =
      ((θ + r) * (1 + d) * r + (1 - d) * (1 - r ^ 2)) := by
    calc
      B * (1 + d) * r = (θ + r) * (1 + d) * r + (1 - d) * (X * r) := by
        unfold B
        field_simp [hdSum.ne'] <;> ring
      _ = _ := by linear_combination (1 - d) * hrX
  have hG0 : (1 - r ^ 2) / 2 ≤ B * (1 + d) * r := by
    rw [hRead]
    have h₁ := mul_nonneg (mul_nonneg (add_pos hθ₀ hr).le hdSum.le) hr.le
    have h₂ := mul_nonneg (show 0 ≤ 1 / 2 - d by linarith only [hd₁]) hrS.le
    nlinarith only [h₁, h₂]
  have hCut : e * (B * (1 + d) * r) ≤ r * d * G := by
    rw [hθe] at hT
    have h := mul_le_mul_of_nonneg_right hT (show 0 ≤ (1 + d) ^ 2 * r by positivity)
    field_simp [hdSum.ne'] at h
    nlinarith only [mul_le_mul_of_nonneg_right h hr.le]
  have heBound : e ≤ 6 * r * d * (1 - A ^ 2) := by
    have h₁ := mul_le_mul_of_nonneg_left hG0 he.le
    have h₂ := mul_le_mul_of_nonneg_left hG' (mul_pos hr hd).le
    apply le_of_mul_le_mul_right _ hrS
    nlinarith only [h₁, h₂, hCut]
  have hh₄ : e * h < (3 / 8) * (A ^ 2 * (1 - A ^ 2)) := by
    have h₁ := mul_le_mul_of_nonneg_right heBound hh.le
    have h₂ := mul_lt_mul_of_pos_right hFee hAt
    nlinarith only [h₁, h₂]
  exact ⟨hA₁, by nlinarith only [hh₄, sq_nonneg (A ^ 2 - 1 / 2)]⟩

/-- A nonpositive deficit coefficient is harmless except for its
explicit positive-tilt allowance. -/
theorem directLast_high_origin_joint_gain {q r d σ ε : ℝ}
    (hq : 1 < q) (hr : 0 < r) (hd : 0 < d) (hdisc : σ ^ 2 < 4 * d)
    (hδr : 0 ≤ d - σ * r) (he : σ - r * (1 + d) ≤ ε) (hε : 0 ≤ ε) :
    let D := 1 - σ * q + d * q ^ 2
    directCayley r q * ((q ^ 2 + σ * q + d) / D) / q ^ 3 ≤
      1 + (q + q⁻¹) * ε / D := by
  let D := 1 - σ * q + d * q ^ 2
  have hq₀ := zero_lt_one.trans hq
  have hD : 0 < D := directResidual_early_den_pos hd hdisc q
  have hB : 0 < 1 + r * q := by positivity
  have h₁ : 1 ≤ 1 + r * q := le_add_of_nonneg_right (mul_pos hr hq₀).le
  have hT := directLast_joint_deficit hq₀ hr hD
  change 1 - directCayley r q * ((q ^ 2 + σ * q + d) / D) / q ^ 3 = _ at hT
  let a := q - q⁻¹
  have ha : 0 < a := sub_pos.mpr (((inv_lt_one₀ hq₀).mpr hq).trans hq)
  have hP : -ε ≤ d * r * a ^ 2 + (d - σ * r) * a + r * (1 + d) - σ := by
    nlinarith only [mul_nonneg hδr ha.le,
      mul_nonneg (mul_pos hd hr).le (sq_nonneg a), he]
  have hN := mul_le_mul_of_nonneg_left hP (add_pos hq₀ (inv_pos.mpr hq₀)).le
  have hB' : D ≤ (1 + r * q) * D := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hD.le
  have hD' : (q + q⁻¹) * -ε / D ≤ (q + q⁻¹) * -ε / ((1 + r * q) * D) := by
    have h := neg_le_neg (div_le_div_of_nonneg_left
      (mul_nonneg (add_pos hq₀ (inv_pos.mpr hq₀)).le hε) hD hB')
    simpa only [← neg_div, ← mul_neg] using h
  have hLower := hD'.trans (div_le_div_of_nonneg_right hN (mul_pos hB hD).le)
  change directCayley r q * ((q ^ 2 + σ * q + d) / D) / q ^ 3 ≤
    1 + (q + q⁻¹) * ε / D
  rw [show (q + q⁻¹) * -ε / D = -((q + q⁻¹) * ε / D) by ring] at hLower
  linarith only [hLower, hT]

end SPR.N7
