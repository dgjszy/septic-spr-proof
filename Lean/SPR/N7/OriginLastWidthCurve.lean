import SPR.N7.OriginLastEarlyCharge
import SPR.N7.LastWordUpperChord

/-!
# The two actual upper jets constrain the same reference quadratic

The exact secant identity uses a single two-root quadratic. The
early logarithmic slope bounds its numerator, and the late slope
forces the original strict distance multiplier in its denominator.
-/

namespace SPR.N7

/-- The strict weighted contradiction can survive only when the
cubic exponent is past two and the same quadratic ratio is past four. -/
theorem originLast_requires_cubic_charge {Qb Qc C Mb Mc j : ℝ}
    (hQb : 0 < Qb) (hQc : 0 < Qc) (hC : 0 < C)
    (hMb : 0 < Mb) (hL : (2 - j) / 2 < C * Mc)
    (hE : 2 * (j - 2) < C * Mb)
    (hsum : Qb * Mb + Qc * Mc < 0) :
    2 < j ∧ 4 * Qb < Qc := by
  have hsum' := mul_neg_of_pos_of_neg hC hsum
  have hj : 2 < j := by
    by_contra! hin
    have hMc : 0 ≤ C * Mc := (by linarith only [hin] : 0 ≤ (2 - j) / 2).trans hL.le
    have hn := add_pos_of_pos_of_nonneg (mul_pos hQb (mul_pos hC hMb))
      (mul_nonneg hQc.le hMc)
    nlinarith only [hn, hsum']
  refine ⟨hj, ?_⟩
  by_contra! hQ
  have hb := mul_lt_mul_of_pos_left hE hQb
  have hc := mul_lt_mul_of_pos_left hL hQc
  have hp := mul_nonneg (sub_nonneg.mpr hQ) (sub_pos.mpr hj).le
  nlinarith only [hsum', hb, hc, hp]

/-- Exact secant comparison for the original reference window.
Both jets pay the same physical early and late distance factors. -/
theorem originLast_width_curve {p r s a b y c d e : ℝ}
    (hs : s < b) (ha : a < b) (hby : b < y) (hyc : y < c) (hcd : c < d) (hde : d < e)
    (hp : p < b) (hr : c < r)
    (hB : lastWordOddWindowSlope p r b / (2 * lastWordOddWindow p r b) <
      1 / (b - a) + 1 / (b - s))
    (hC : lastWordOddWindowSlope p r c / (2 * lastWordOddWindow p r c) <
      -1 / (d - c) - 1 / (e - c)) :
    let h := c - b
    let A := (b - a) / h
    let S := (b - s) / h
    let D := (d - y) / (d - c)
    lastWordOddWindow p r c / lastWordOddWindow p r b < (1 + 1 / A + 1 / S) / D := by
  let q := lastWordOddWindow p r
  let h := c - b
  let A := (b - a) / h
  let S := (b - s) / h
  let D := (d - y) / (d - c)
  let M := lastWordOddWindowSlope p r b / (2 * q b)
  let N := lastWordOddWindowSlope p r c / (2 * q c)
  have hh : 0 < h := sub_pos.mpr (hby.trans hyc)
  have hqb : 0 < q b := mul_pos (sub_pos.mpr hp) (sub_pos.mpr (hby.trans (hyc.trans hr)))
  have hqc : 0 < q c := mul_pos (sub_pos.mpr (hp.trans (hby.trans hyc))) (sub_pos.mpr hr)
  have hdc := sub_pos.mpr hcd
  have hec := sub_pos.mpr (hcd.trans hde)
  have hD : 0 < D := div_pos (sub_pos.mpr (hyc.trans hcd)) hdc
  have hND : D < 1 - h * N := by
    have hCmul := mul_lt_mul_of_pos_left hC hh
    have hs := div_pos hh hec
    have hm := div_lt_div_of_pos_right (sub_lt_sub_left hby c) hdc
    have he : D = 1 + (c - y) / (d - c) := by
      unfold D
      field_simp [hdc.ne']
      ring
    rw [he]
    change h * N < h * (-1 / (d - c) - 1 / (e - c)) at hCmul
    change (c - y) / (d - c) < h / (d - c) at hm
    have hex : h * (-1 / (d - c) - 1 / (e - c)) = -h / (d - c) - h / (e - c) := by
      ring
    rw [hex, neg_div] at hCmul
    linarith only [hCmul, hs, hm]
  have hDM : 1 + h * M < 1 + 1 / A + 1 / S := by
    have hBmul := mul_lt_mul_of_pos_left hB hh
    have hA : 1 / A = h / (b - a) := by unfold A; rw [one_div_div]
    have hS : 1 / S = h / (b - s) := by unfold S; rw [one_div_div]
    rw [hA, hS]
    change h * M < h * (1 / (b - a) + 1 / (b - s)) at hBmul
    have hex : h * (1 / (b - a) + 1 / (b - s)) = h / (b - a) + h / (b - s) := by
      ring
    rw [hex] at hBmul
    linarith only [hBmul]
  have he : q c * (1 - h * N) = q b * (1 + h * M) := by
    unfold h M N
    field_simp [hqb.ne', hqc.ne']
    unfold q lastWordOddWindow lastWordOddWindowSlope
    ring
  have h := (mul_lt_mul_of_pos_left hND hqc).trans (by
    rw [he]
    exact mul_lt_mul_of_pos_left hDM hqb)
  change q c / q b < (1 + 1 / A + 1 / S) / D
  apply (div_lt_div_iff₀ hqb hD).mpr
  simpa only [mul_comm] using h

end SPR.N7
