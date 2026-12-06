import SPR.N7.DirectResidualEarlyWindow

/-!
# Root location from the strict early-window bound

The first square contact is between the first two true poles
of the same five lower rows. Both later factors are positive
after their prescribed sign change.
-/

namespace SPR.N7

/-- A pole strictly after the frequency has a positive
opposite-sheet factor smaller than the inverse frequency. -/
theorem directCayley_later_bound {q v : ℝ} (hq : 0 < q) (hqv : q < v) :
    0 < -directCayley v q ∧ -directCayley v q < q⁻¹ := by
  have hv := hq.trans hqv
  have hD : 0 < 1 + v * q := by positivity
  unfold directCayley
  rw [← neg_div, neg_sub, ← one_div]
  refine ⟨div_pos (sub_pos.mpr hqv) hD, (div_lt_div_iff₀ hD hq).mpr ?_⟩
  nlinarith only [sq_nonneg q]

/-- The true first square root of the small conjugate branch
lies strictly beyond the center of the residual quadratic. -/
theorem directResidual_first_contact_gt_one {r h u v w d s q : ℝ}
    (hr : 0 < r) (hrh : r < h) (hhu : h < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (hd : 0 < d) (hd₁ : d < 1) (hdis : s ^ 2 < 4 * d)
    (he : (1 - d) * s = d * ((r⁻¹ - r) - 3 * (h⁻¹ - h)))
    (hW : 0 ≤ (1 + d) ^ 2 - s ^ 2 -
      d * ((r⁻¹ - r) ^ 2 - 3 * (h⁻¹ - h) * (r⁻¹ - r) + 3 * (h⁻¹ - h) ^ 2))
    (hcontact : directCayley r q * directCayley u q *
      ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
      ((-directCayley v q) * (-directCayley w q)) = 1) : 1 < q := by
  by_contra! hq₁
  have hh := hr.trans hrh
  have hhq := hhu.trans huq
  have hq := hh.trans hhq
  have hR : 0 < directCayley r q :=
    div_pos (sub_pos.mpr (hrh.trans hhq)) (by positivity)
  have hP : 0 < (q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2) :=
    div_pos (by nlinarith only [hdis, sq_nonneg (2 * q + s)])
      (directResidual_early_den_pos hd hdis q)
  have hU := directCayley_strictAnti hh.le hq.le hhu
  have hlim := directResidual_early_window hr hrh hhq hq₁ hd hd₁ hdis he hW
  have hLeft := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hU hR) hP).trans hlim
  obtain ⟨hv₀, hv₁⟩ := directCayley_later_bound hq hqv
  obtain ⟨hw₀, hw₁⟩ := directCayley_later_bound hq (hqv.trans hvw)
  have hRight := mul_lt_mul hv₁ hw₁.le hw₀ (inv_pos.mpr hq).le
  have h := mul_lt_mul hLeft hRight.le (mul_pos hv₀ hw₀) (sq_nonneg q)
  rw [hcontact, ← pow_two, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow] at h
  exact (lt_irrefl 1) h

end SPR.N7
