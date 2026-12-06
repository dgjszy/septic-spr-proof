import Mathlib.Tactic

/-!
# Two actual early comparisons bound the middle pole

The discriminant and the first height both concern the same
reference pair. Together they force its middle square parameter
past three, even when one of the ordinary width coefficients is zero.
-/

namespace SPR.N7

/-- The two early inequalities of the zero-constant flat chart
exclude the whole range where the middle squared parameter is at most three. -/
theorem lastWord_middle_square_gt_three {R p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hq₁ : q < 1) (hR : 1 + 2 * p < R)
    (hdisc : (1 - q) * ((6 + 2 * p) * (R + p) + (1 - p) ^ 2 * (1 + q)) <
      (R - 1 - 2 * p) ^ 2)
    (hheight : R * q * (1 - p) + p * (1 + 3 * p) * q + (1 + p) * q ^ 2 <
      p * (1 + p) * R) :
    3 < R := by
  by_contra! hR₃
  let e := 1 - p
  let a := 1 + 2 * p
  have hp₁ : p < 1 := by linarith only [hR, hR₃]
  have he : 0 < e := sub_pos.mpr hp₁
  have he₁ : e < 1 := sub_lt_self _ hp
  have hR₀ : 0 < R := by linarith only [hR, hp]
  have ha : 0 < a := by unfold a; positivity
  have har : a < R := hR
  have hQ := sub_pos.mpr hq₁
  have hprod : 6 * R ≤ (6 + 2 * p) * (R + p) + (1 - p) ^ 2 * (1 + q) := by
    nlinarith only [mul_pos hp hR₀, sq_nonneg p, hp,
      mul_nonneg (sq_nonneg (1 - p)) (add_pos zero_lt_one hq).le]
  have hdis' : (1 - q) * (6 * R) < (R - a) ^ 2 := by
    exact (mul_le_mul_of_nonneg_left hprod hQ.le).trans_lt (by
      convert hdisc using 1 <;> unfold a <;> ring)
  have hmon : (R - a) ^ 2 * 3 ≤ (3 - a) ^ 2 * R := by
    have hA₂ : a ^ 2 ≤ R ^ 2 := (sq_le_sq₀ ha.le hR₀.le).mpr har.le
    have hRs := mul_nonneg (sub_nonneg.mpr hR₃) hR₀.le
    have hdiff : 0 ≤ 3 * R - a ^ 2 := by linarith only [hA₂, hRs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR₃) hdiff]
  have hcut : 1 - q < 2 * e ^ 2 / 9 := by
    have hA : 3 - a = 2 * e := by unfold a e; ring
    rw [hA] at hmon
    have hp : (1 - q) * (18 * R) < (2 * e) ^ 2 * R := by
      nlinarith only [hdis', hmon]
    have heq : (1 - q) * (18 * R) = (18 * (1 - q)) * R := by ring
    rw [heq] at hp
    have ht : 18 * (1 - q) < (2 * e) ^ 2 := lt_of_mul_lt_mul_right hp hR₀.le
    nlinarith only [ht]
  let Q (r s : ℝ) := r * s * (1 - p) + p * (1 + 3 * p) * s +
    (1 + p) * s ^ 2 - p * (1 + p) * r
  have hQr : Q R q < 0 := sub_neg.mpr hheight
  have hcoeff : q * (1 - p) - p * (1 + p) < 0 := by
    by_contra! hs
    have ha := mul_nonneg hR₀.le hs
    have hb := mul_pos (mul_pos hp (by positivity : 0 < 1 + 3 * p)) hq
    have hc := mul_nonneg (add_pos zero_lt_one hp).le (sq_nonneg q)
    unfold Q at hQr
    nlinarith only [ha, hb, hc, hQr]
  have hQ₃ : Q 3 q < 0 := by
    have he := mul_le_mul_of_nonpos_right hR₃ hcoeff.le
    have hh : Q 3 q ≤ Q R q := by unfold Q; linarith only [he]
    exact hh.trans_lt hQr
  have hOne : Q 3 1 = 4 * e := by unfold Q e; ring
  have hDiff : Q 3 1 - Q 3 q =
      (1 - q) * (3 * (1 - p) + p * (1 + 3 * p) + (1 + p) * (q + 1)) := by
    unfold Q
    ring
  have hBd : 3 * (1 - p) + p * (1 + 3 * p) + (1 + p) * (q + 1) ≤ 8 := by
    have hpow := (sq_le_sq₀ hp.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hp₁.le
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hq₁.le 1)
      (add_pos zero_lt_one hp).le
    nlinarith only [hpow, hmul]
  have hFee := mul_le_mul_of_nonneg_left hBd hQ.le
  have hEe := mul_pos he (sub_pos.mpr he₁)
  rw [hOne] at hDiff
  nlinarith only [hQ₃, hDiff, hcut, hFee, hEe, he]

end SPR.N7
