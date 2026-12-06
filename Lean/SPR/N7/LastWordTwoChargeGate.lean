import SPR.N7.LastWordLateMovingPoint
import SPR.N7.LastWordLateFactorReadout
import SPR.N7.LastWordEarlyJetCharge

/-!
# The late moving-point inequality pays the true weighted contact charge

The positive physical distance multiplier raises the late slope.
Its contribution is kept with both late source increments and the
normalized ordinary logarithmic order.
-/

namespace SPR.N7

/-- A strict moving-point fee gives the late charge allowance
in the original physical coordinate. -/
theorem lastWord_late_cross_charge_of_motion {o y c d e z f Hy Hc J P j M K χ : ℝ}
    (hoc : o < c) (hyc : y < c) (hcd : c < d) (hde : d < e)
    (hez : e < z) (hzf : z < f) (hHy : 0 < Hy) (hHc : 0 < Hc) (hJ : 0 < J) (hK : 0 ≤ K)
    (hSlope : J ≤ (c - o) * (1 - Hy / Hc) / (c - y))
    (hgate : K * min 1 χ ≤ J)
    (hmove : ∀ t ∈ Set.Ioo y d, (d - y) * χ ≤ d - t → t < c)
    (hM :
      let A := (d - y) / (d - c) * ((e - y) / (e - c))
      let Z := (z - y) * (f - c) / ((z - c) * (f - y))
      M = A * (Z * (Hc / Hy) - 1) / (c - y) +
        (c - y) / ((d - c) * (e - c)) + P / (c - o) - (1 + j) / (2 * (c - o))) :
    K + P - (1 + j) / 2 + (c - o) * (c - y) / ((d - c) * (e - c)) < (c - o) * M := by
  let A := (d - y) / (d - c)
  let B := (e - y) / (e - c)
  have hA : 0 < A := div_pos (sub_pos.mpr (hyc.trans hcd)) (sub_pos.mpr hcd)
  have hB : 1 < B := (one_lt_div (sub_pos.mpr (hcd.trans hde))).mpr (sub_lt_sub_left hyc _)
  have hK' : K < A * J := by
    rcases hK.eq_or_lt with h | h
    · rw [← h]
      exact mul_pos hA hJ
    exact lastWord_late_moving_charge hyc hcd hJ h hgate hmove
  have hK'' : K < (A * B) * J := by
    have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hB hA) hJ
    rw [mul_one] at h
    exact hK'.trans h
  have hSource : 0 ≤ (c - o) * (1 / (z - y) - 1 / (f - y)) := by
    have hyz := hyc.trans (hcd.trans (hde.trans hez))
    exact mul_nonneg (sub_pos.mpr hoc).le (sub_nonneg.mpr
      (one_div_le_one_div_of_le (sub_pos.mpr hyz) (sub_le_sub_right hzf.le _)))
  have hAdd := mul_nonneg (mul_pos hA (zero_lt_one.trans hB)).le hSource
  have h := lastWord_late_cross_charge hoc hyc hcd hde hez hzf hHy hHc hJ.le hSlope hM
  dsimp only at h
  change (c - o) * M ≥ (A * B) * (J + _) + _ + P - (1 + j) / 2 at h
  nlinarith only [h, hK'', hAdd]

/-- For quadratic ordinary odd width, the late gate and the strict
physical early fee contradict the original same-reference chord. -/
theorem lastWord_two_charge_contradiction {o c Qb Qc early late K P j : ℝ}
    (hoc : o < c) (hQb : 0 < Qb) (hQc : 0 < Qc) (hearly : 0 < early)
    (hangle : (1 + j) / 2 - P ≤ K)
    (hlate : K + P - (1 + j) / 2 < (c - o) * late)
    (hchord : Qb * early + Qc * late < 0) : False := by
  have h : 0 < (c - o) * late := by linarith only [hangle, hlate]
  have hlate₀ := pos_of_mul_pos_right h (sub_pos.mpr hoc).le
  exact hchord.not_gt (add_pos (mul_pos hQb hearly) (mul_pos hQc hlate₀))

end SPR.N7
