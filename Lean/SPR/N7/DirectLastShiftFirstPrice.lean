import SPR.N7.DirectLastFlatHeadGeometry

/-!
# The first physical price under a leftward origin comparison

Translate the same three poles and the same first contact. The first
negative divided-difference term becomes less negative after scaling
by the middle distance, while the last positive term increases.
-/

namespace SPR.N7

/-- The first price stays strictly positive when the origin moves left. -/
theorem directLast_shift_first_price {A x y z s o : ℝ}
    (hx : 0 < x) (hxs : x < s) (hsy : s < y) (hyz : y < z) (ho : o ≤ 0)
    (hPrice : 0 < lastWordDD x y z (fun t ↦ (t - s) * (√((t - A) ^ 2 + 4) / t))) :
    0 < lastWordDD (x - o) (y - o) (z - o)
      (fun t ↦ (t - (s - o)) * (√((t - (A - o)) ^ 2 + 4) / t)) := by
  let S (t : ℝ) := √((t - A) ^ 2 + 4)
  let F (t : ℝ) := (t - s) * S t
  let a := F x / ((x - y) * (x - z))
  let b := F y / ((y - x) * (y - z))
  let c := F z / ((z - x) * (z - y))
  have hxy := hxs.trans hsy
  have hxz := hxy.trans hyz
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hxo : 0 < x - o := sub_pos.mpr (ho.trans_lt hx)
  have hyo : 0 < y - o := sub_pos.mpr (ho.trans_lt hy)
  have hzo : 0 < z - o := sub_pos.mpr (ho.trans_lt hz)
  have ha : a < 0 := by
    unfold a F
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hxs)
      (Real.sqrt_pos.mpr (by positivity))) (mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (sub_neg.mpr hxz))
  have hc : 0 < c := by
    unfold c F
    exact div_pos (mul_pos (sub_pos.mpr (hsy.trans hyz)) (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos (sub_pos.mpr hxz) (sub_pos.mpr hyz))
  have hFirst : (y - o) / (x - o) ≤ y / x := by
    apply (div_le_div_iff₀ hxo hx).mpr
    nlinarith only [mul_nonneg (neg_nonneg.mpr ho) (sub_nonneg.mpr hxy.le)]
  have hLast : y / z ≤ (y - o) / (z - o) := by
    apply (div_le_div_iff₀ hz hzo).mpr
    nlinarith only [mul_nonneg (neg_nonneg.mpr ho) (sub_nonneg.mpr hyz.le)]
  have hIn : 0 < a * (y / x) + b + c * (y / z) := by
    have h := mul_pos hPrice hy
    convert h using 1
    unfold lastWordDD a b c F S
    field_simp [hx.ne', hy.ne', hz.ne', hxy.ne, hxy.ne', hyz.ne, hyz.ne', hxz.ne, hxz.ne',
      sub_ne_zero.mpr hxy.ne, sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr hyz.ne,
      sub_ne_zero.mpr hyz.ne', sub_ne_zero.mpr hxz.ne, sub_ne_zero.mpr hxz.ne'] <;> ring
  have hOut : 0 < a * ((y - o) / (x - o)) + b + c * ((y - o) / (z - o)) := by
    linarith only [hIn, mul_le_mul_of_nonpos_left hFirst ha.le, mul_le_mul_of_nonneg_left hLast hc.le]
  apply pos_of_mul_pos_left _ hyo.le
  convert hOut using 1
  unfold lastWordDD a b c F S
  dsimp only
  rw [show x - o - (s - o) = x - s by ring, show y - o - (s - o) = y - s by ring,
    show z - o - (s - o) = z - s by ring,
    show x - o - (A - o) = x - A by ring, show y - o - (A - o) = y - A by ring,
    show z - o - (A - o) = z - A by ring,
    show x - o - (y - o) = x - y by ring, show x - o - (z - o) = x - z by ring,
    show y - o - (x - o) = y - x by ring, show y - o - (z - o) = y - z by ring,
    show z - o - (x - o) = z - x by ring, show z - o - (y - o) = z - y by ring]
  field_simp [hxo.ne', hyo.ne', hzo.ne',
    sub_ne_zero.mpr hxy.ne, sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr hyz.ne,
    sub_ne_zero.mpr hyz.ne', sub_ne_zero.mpr hxz.ne, sub_ne_zero.mpr hxz.ne'] <;> ring

/-- The first physical price alone determines its exact flat height. -/
theorem directLast_flat_first_price {A x y z s : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hs : 0 < s)
    (h : 0 < lastWordDD x y z (fun t ↦ (t - s) * (√((t - A) ^ 2 + 4) / t))) :
    lastWordFlatFrequency A s <
      directLastFirstHeight (lastWordFlatPole A x) (lastWordFlatPole A y) (lastWordFlatPole A z) := by
  let v := lastWordFlatFrequency A
  let u (t : ℝ) := lastWordFlatPole A t
  let F (t : ℝ) := √((t - A) ^ 2 + 4) / t
  let μ := 1 / lastWordFlatAmplitude A
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hμ : 0 < μ := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hxy' := lastWordFlatFrequency_strictMonoOn A hx hy hxy
  have hyz' := lastWordFlatFrequency_strictMonoOn A hy hz hyz
  have hB (a : ℝ) (ha : 0 < a) :
      F (lastWordPhysicalFrequency A (v a)) = μ * lastWordFlatAmplitude (v a) := by
    unfold F μ
    rw [lastWordFlat_amplitude_ratio (lastWordFlatFrequency_lt ha)]
    ring
  have hP := lastWord_flat_price_positive (a := v s) (ε := 1) hxy' hyz'
    (lastWordFlatFrequency_lt hz) (lastWordFlatFrequency_lt hs) hμ (hB x hx) (hB y hy) (hB z hz)
    (by simpa only [lastWordPhysicalFrequency_flat hx, lastWordPhysicalFrequency_flat hy,
      lastWordPhysicalFrequency_flat hz, lastWordPhysicalFrequency_flat hs, one_mul, F, v] using h)
  have hPrice : 0 < lastWordDD (v x) (v y) (v z)
      (fun t ↦ (t - v s) * lastWordFlatAmplitude t) := by simpa only [one_mul] using hP
  have hU (a : ℝ) (ha : 0 < a) : v a = u a - (u a)⁻¹ :=
    (directLast_flat_pole_geometry ha).2.2.2.2
  obtain ⟨hj, hFirst⟩ := lastWordFlat_first_price_formula (u := u x) (v := u y) (w := u z)
    (lastWordCayleyCoordinate_pos _ _) (lastWordCayleyCoordinate_strictMono 0 hxy')
    (lastWordCayleyCoordinate_strictMono 0 hyz')
  rw [hU x hx, hU y hy, hU z hz, hFirst (v s)] at hPrice
  exact sub_pos.mp (pos_of_mul_pos_left hPrice hj.le)

end SPR.N7
