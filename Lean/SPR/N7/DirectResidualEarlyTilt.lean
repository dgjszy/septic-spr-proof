import SPR.N7.DirectResidualLargeOrigin

/-!
# The tilt bound for the small conjugate branch

The absent ordinary quadratic width gives the relation between
the conjugate tilt and its constant. The ordinary linear width
then compares the joint tilt with the two actual real factors.
-/

namespace SPR.N7

/-- The positive tilt is bounded by the sum of the physical origin
and the negative-root parameter under the Cayley addition formula. -/
theorem directResidual_early_tilt {r h d s : ℝ}
    (hr : 0 < r) (hrh : r < h) (hh₁ : h < 1) (hd : 0 < d) (hd₁ : d < 1)
    (hs₀ : 0 < s) (hdis : s ^ 2 < 4 * d)
    (he : (1 - d) * s = d * ((r⁻¹ - r) - 3 * (h⁻¹ - h)))
    (hW : 0 ≤ (1 + d) ^ 2 - s ^ 2 -
      d * ((r⁻¹ - r) ^ 2 - 3 * (h⁻¹ - h) * (r⁻¹ - r) + 3 * (h⁻¹ - h) ^ 2)) :
    s / (1 + d) < (r + h) / (1 + r * h) := by
  let A := h⁻¹ - h
  let X := r⁻¹ - r
  let K := X - 3 * A
  let L := X ^ 2 - 3 * A * X + 3 * A ^ 2
  let R := (r + h) / (1 + r * h)
  let S := s / (1 + d)
  let J := d⁻¹ + d
  let H := d⁻¹ - d
  let M := r⁻¹ + r + (h⁻¹ + h)
  have hh := hr.trans hrh
  have hr₁ := hrh.trans hh₁
  have hA : 0 < A := by
    have h := (one_lt_inv₀ hh).mpr hh₁
    unfold A
    linarith only [h, hh₁]
  have hX : 0 < X := by
    have h := (one_lt_inv₀ hr).mpr hr₁
    unfold X
    linarith only [h, hr₁]
  have hK : 0 < K := by
    change (1 - d) * s = d * K at he
    have h := mul_pos (sub_pos.mpr hd₁) hs₀
    rw [he] at h
    exact pos_of_mul_pos_right h hd.le
  have hKX : K < X := by unfold K; linarith only [hA]
  have hR : 0 < R := by unfold R; positivity
  have hR₁ : R < 1 := by
    unfold R
    apply (div_lt_one (by positivity)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hr₁) (sub_pos.mpr hh₁)]
  have hS : 0 < S := by unfold S; positivity
  have hs₁ : s < 1 + d := by
    apply (sq_lt_sq₀ hs₀.le (by positivity)).mp
    nlinarith only [hdis, sq_nonneg (1 - d)]
  have hS₁ : S < 1 := (div_lt_one (by positivity : 0 < 1 + d)).mpr hs₁
  have hJ : 0 < J := by unfold J; positivity
  have hH : 0 < H := by
    have h := (one_lt_inv₀ hd).mpr hd₁
    unfold H
    linarith only [h, hd₁]
  have hK' : K = S * H := by
    unfold S H
    have hd' : 0 < 1 + d := by positivity
    field_simp [hd.ne', hd'.ne']
    change (1 - d) * s = d * K at he
    linear_combination -(1 + d) * he
  have hJ' : J ^ 2 = H ^ 2 + 4 := by
    unfold J H
    field_simp [hd.ne']
    ring
  have hM : 0 < M := by unfold M; positivity
  have hR' : (1 - R ^ 2) * M = R * (A * X) := by
    unfold R M A X
    have hd' : 0 < 1 + r * h := by positivity
    field_simp [hd'.ne', hr.ne', hh.ne']
    ring
  have hW' : L ≤ (1 - S ^ 2) * (2 + J) := by
    have hd' : 0 < 1 + d := by positivity
    have hEq : d * ((1 - S ^ 2) * (2 + J)) = (1 + d) ^ 2 - s ^ 2 := by
      unfold S J
      field_simp [hd.ne', hd'.ne']
      ring
    apply (le_of_mul_le_mul_left _ hd)
    rw [hEq]
    change 0 ≤ (1 + d) ^ 2 - s ^ 2 - d * L at hW
    linarith only [hW]
  have hLX : A * X < L := by
    have hXA : 0 < X - A := by unfold K at hK; linarith only [hK, hA]
    unfold L
    unfold K at hK
    nlinarith only [mul_pos hXA hK]
  by_contra! hSR
  change R ≤ S at hSR
  have hRR : R ^ 2 ≤ S ^ 2 := (sq_le_sq₀ hR.le hS.le).mpr hSR
  have hRH : R * H ≤ K := by rw [hK']; exact mul_le_mul_of_nonneg_right hSR hH.le
  have hRH₂ := (sq_le_sq₀ (mul_pos hR hH).le hK.le).mpr hRH
  have hRX : R * J < r⁻¹ + r := by
    have hX' : (r⁻¹ + r) ^ 2 = X ^ 2 + 4 := by
      unfold X
      field_simp [hr.ne']
      ring
    have hRJ : (R * J) ^ 2 = (R * H) ^ 2 + 4 * R ^ 2 := by
      rw [mul_pow, hJ']
      ring
    have hK₂ := (sq_lt_sq₀ hK.le hX.le).mpr hKX
    have hR₂ := (sq_lt_sq₀ hR.le zero_le_one).mpr hR₁
    apply (sq_lt_sq₀ (mul_pos hR hJ).le (by positivity)).mp
    rw [hRJ, hX']
    nlinarith only [hRH₂, hK₂, hR₂]
  have hRA : 2 * R < h⁻¹ + h := by
    have hi : h⁻¹ * h = 1 := inv_mul_cancel₀ hh.ne'
    have hamin : 2 ≤ h⁻¹ + h := by
      have hs := sq_nonneg (h⁻¹ - h)
      have hpos : 0 ≤ h⁻¹ + h := by positivity
      have hsum : 4 ≤ (h⁻¹ + h) ^ 2 := by nlinarith only [hi, hs]
      exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hpos).mp (by norm_num; exact hsum)
    linarith only [hR₁, hamin]
  have hRM : R * (2 + J) < M := by
    unfold M
    nlinarith only [hRX, hRA]
  have hMcomp : (1 - R ^ 2) * (2 + J) < A * X := by
    apply (lt_of_mul_lt_mul_left _ hR.le)
    calc
      R * ((1 - R ^ 2) * (2 + J)) = (1 - R ^ 2) * (R * (2 + J)) := by ring
      _ < (1 - R ^ 2) * M := by
        exact mul_lt_mul_of_pos_left hRM
          (sub_pos.mpr (by simpa using (sq_lt_sq₀ hR.le zero_le_one).mpr hR₁))
      _ = R * (A * X) := hR'
  have hcmp := mul_le_mul_of_nonneg_right (sub_le_sub_left hRR 1) (by positivity : 0 ≤ 2 + J)
  linarith only [hW', hcmp, hMcomp, hLX]

end SPR.N7
