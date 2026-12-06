import SPR.N7.LastWordResidualRatio

/-!
# The same source forces the strict ratio at the last two poles

The two spectral readings share the same upper factor gain.
The actual lower-odd roots and the actual reference odd roots
give the same three-factor ratio on both sides.
-/

namespace SPR.N7

/-- The strict source and reference root orders bound their two-pole
ratios, and give the exact residual ordering after cancellation. -/
theorem lastWord_same_source_pole_ratio {a b q c d w e g z f u v γ Hq Hw : ℝ}
    (ha : a < g) (hgb : g < b) (hbu : b < u) (huq : u < q)
    (hqv : q < v) (hvc : v < c) (hcz : c < z) (hzd : z < d)
    (hdw : d < w) (hwe : w < e) (hef : e < f)
    (hq : 0 < q) (hγ : 0 < γ)
    (hsource :
      ((w - u) * (w - v)) / ((q - u) * (v - q)) =
        q / w * (((w - a) * (w - b) * (e - w)) / ((q - a) * (q - b) * (e - q))) ^ 2 *
          (((q - g) * (z - q) * (f - q)) / ((w - g) * (w - z) * (f - w))))
    (hsq : γ * ((q - a) * (q - b) * (e - q)) ^ 2 = ((c - q) * (d - q)) ^ 2 * Hq)
    (hsw : γ * ((w - a) * (w - b) * (e - w)) ^ 2 = ((w - c) * (w - d)) ^ 2 * Hw) :
    Hq / q ^ 2 < Hw / w ^ 2 := by
  have hqa := ha.trans (hgb.trans (hbu.trans huq))
  have hbq := hbu.trans huq
  have hqc := hqv.trans hvc
  have hqd := hqc.trans (hcz.trans hzd)
  have hqw := hqd.trans hdw
  have hcw := hcz.trans (hzd.trans hdw)
  have hqg := hgb.trans hbq
  have hqz := hqc.trans hcz
  have hw := hq.trans hqw
  let A := (w - a) / (q - a)
  let B := (w - b) / (q - b)
  let C := (w - c) / (c - q)
  let D := (w - d) / (d - q)
  let E := (e - w) / (e - q)
  let S := ((q - g) * (z - q) * (f - q)) / ((w - g) * (w - z) * (f - w))
  have hA : 0 < A := div_pos (sub_pos.mpr (hqa.trans hqw)) (sub_pos.mpr hqa)
  have hB : 0 < B := div_pos (sub_pos.mpr (hbq.trans hqw)) (sub_pos.mpr hbq)
  have hC : 0 < C := div_pos (sub_pos.mpr hcw) (sub_pos.mpr hqc)
  have hD : 0 < D := div_pos (sub_pos.mpr hdw) (sub_pos.mpr hqd)
  have hE : 0 < E := div_pos (sub_pos.mpr hwe) (sub_pos.mpr (hqw.trans hwe))
  have hs₁ := lastWord_left_ratio_lt ha hqg hqw
  have hs₂ := lastWord_middle_ratio_lt hqz hzd hdw
  have hs₃ := lastWord_right_ratio_lt hqw hwe hef
  have hS : S ≤ 1 / (A * D * E) := by
    have hs₀ := mul_le_mul hs₁.le hs₂.le
      (div_nonneg (sub_pos.mpr hqz).le (sub_pos.mpr (hzd.trans hdw)).le)
      (div_nonneg (sub_pos.mpr hqa).le (sub_pos.mpr (hqa.trans hqw)).le)
    have h := mul_le_mul hs₀ hs₃.le
      (div_nonneg (sub_pos.mpr (hqw.trans (hwe.trans hef))).le (sub_pos.mpr (hwe.trans hef)).le)
      (mul_nonneg (div_nonneg (sub_pos.mpr hqa).le (sub_pos.mpr (hqa.trans hqw)).le)
        (div_nonneg (sub_pos.mpr hqd).le (sub_pos.mpr hdw).le))
    have hleft : S = (q - g) / (w - g) * ((z - q) / (w - z)) * ((f - q) / (f - w)) := by
      unfold S
      rw [div_mul_div_comm, div_mul_div_comm]
    have hright : 1 / (A * D * E) =
        (q - a) / (w - a) * ((d - q) / (w - d)) * ((e - q) / (e - w)) := by
      unfold A D E
      rw [one_div, mul_inv, mul_inv, inv_div, inv_div, inv_div]
    rw [hleft, hright]
    exact h
  have hratio₁ := lastWord_reference_left_ratio_lt hbu huq hqw
  have hratio₂ := lastWord_reference_middle_ratio_lt hqv hvc hcw
  have hpairs : B * C < ((w - u) * (w - v)) / ((q - u) * (v - q)) := by
    rw [← div_mul_div_comm]
    exact (mul_lt_mul_of_pos_right hratio₁ hC).trans_le
      (mul_le_mul_of_nonneg_left hratio₂.le
        (div_nonneg (sub_pos.mpr (huq.trans hqw)).le (sub_pos.mpr huq).le))
  have hP : A * B * E = ((w - a) * (w - b) * (e - w)) / ((q - a) * (q - b) * (e - q)) := by
    unfold A B E
    rw [div_mul_div_comm, div_mul_div_comm]
  have hcost : B * C < q / w * (A * B * E) ^ 2 * S := by
    rw [hP]
    exact hpairs.trans_eq hsource
  have h := lastWord_ratio_from_products hq hw hA hB hC hD hE hS hcost
  have hDread : C * D = ((w - c) * (w - d)) / ((c - q) * (d - q)) := by
    unfold C D
    rw [div_mul_div_comm]
  rw [hDread, hP] at h
  exact lastWord_residual_ratio_from_amplitudes hq hw
    (mul_pos (mul_pos (sub_pos.mpr hqa) (sub_pos.mpr hbq)) (sub_pos.mpr (hqw.trans hwe)))
    (mul_pos (mul_pos (sub_pos.mpr (hqa.trans hqw)) (sub_pos.mpr (hbq.trans hqw)))
      (sub_pos.mpr hwe))
    (mul_pos (sub_pos.mpr hqc) (sub_pos.mpr hqd))
    (mul_pos (sub_pos.mpr hcw) (sub_pos.mpr hdw))
    hγ hsq hsw h

end SPR.N7
