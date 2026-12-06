import SPR.N7.LastWordUpperChord

/-!
# The genuine early upper tangent always pays a strict fee

The three positive geometric ratios come from the same five
lower contact locations and the same first and last reference
poles. The exact early upper derivative then gives the remainder
with its physical odd-width logarithmic derivative included.
-/

namespace SPR.N7

/-- The true early signed amplitude from the three upper-even
and two lower-even contact factors. -/
noncomputable def lastWordLeftAmplitude (s a d e f t : ℝ) : ℝ :=
  ((t - s) * (t - a) * (f - t)) / ((d - t) * (e - t))

/-- The early chord ratio strictly dominates the product of
the two distances to the actual early lower contacts. -/
theorem lastWord_early_factor_lower {o x s a b y d e z f : ℝ}
    (hox : o < x) (hxs : x < s) (hsa : s < a) (hab : a < b) (hby : b < y)
    (hyd : y < d) (hde : d < e) (hez : e < z) (hzf : z < f) :
    ((y - a) * (y - s)) / ((b - a) * (b - s)) <
      lastWordEarlyFactor o x z b y (lastWordLeftAmplitude s a d e f b)
        (lastWordLeftAmplitude s a d e f y) := by
  let R := ((y - a) * (y - s)) / ((b - a) * (b - s))
  let A := (b - o) * (y - x) / ((y - o) * (b - x))
  let B := (z - y) * (d - b) / ((z - b) * (d - y))
  let C := (f - y) * (e - b) / ((f - b) * (e - y))
  have hbs := sub_pos.mpr (hsa.trans hab)
  have hba := sub_pos.mpr hab
  have hys := sub_pos.mpr (hsa.trans (hab.trans hby))
  have hya := sub_pos.mpr (hab.trans hby)
  have hbo := sub_pos.mpr (hox.trans (hxs.trans (hsa.trans hab)))
  have hyo := sub_pos.mpr (hox.trans (hxs.trans (hsa.trans (hab.trans hby))))
  have hbx := sub_pos.mpr (hxs.trans (hsa.trans hab))
  have hyx := sub_pos.mpr (hxs.trans (hsa.trans (hab.trans hby)))
  have hdb := sub_pos.mpr (hby.trans hyd)
  have hdy := sub_pos.mpr hyd
  have heb := sub_pos.mpr (hby.trans (hyd.trans hde))
  have hey := sub_pos.mpr (hyd.trans hde)
  have hzb := sub_pos.mpr (hby.trans (hyd.trans (hde.trans hez)))
  have hzy := sub_pos.mpr (hyd.trans (hde.trans hez))
  have hfb := sub_pos.mpr (hby.trans (hyd.trans (hde.trans (hez.trans hzf))))
  have hfy := sub_pos.mpr (hyd.trans (hde.trans (hez.trans hzf)))
  have hR : 0 < R := div_pos (mul_pos hya hys) (mul_pos hba hbs)
  have hA : 1 < A := by
    unfold A
    apply (one_lt_div (mul_pos hyo hbx)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hby) (sub_pos.mpr hox)]
  have hB : 1 < B := by
    unfold B
    apply (one_lt_div (mul_pos hzb hdy)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hby) (sub_pos.mpr (hde.trans hez))]
  have hC : 1 < C := by
    unfold C
    apply (one_lt_div (mul_pos hfb hey)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hby) (sub_pos.mpr (hez.trans hzf))]
  have he : lastWordEarlyFactor o x z b y (lastWordLeftAmplitude s a d e f b)
      (lastWordLeftAmplitude s a d e f y) = R * (A * (B * C)) := by
    unfold lastWordEarlyFactor lastWordLeftAmplitude lastWordOuterWindow R A B C
    field_simp [hbs.ne', hba.ne', hyo.ne', hbx.ne', hdy.ne', hey.ne', hzb.ne', hfb.ne',
      hdb.ne', heb.ne']
    <;> ring
  rw [he]
  have hmul {a b : ℝ} (ha : 1 < a) (hb : 1 < b) : 1 < a * b := by
    have h := mul_lt_mul ha hb.le zero_lt_one (zero_lt_one.trans ha).le
    simpa only [one_mul, mul_one] using h
  have hABC : 1 < A * (B * C) := hmul hA (hmul hB hC)
  simpa only [mul_one] using mul_lt_mul_of_pos_left hABC hR

/-- The early tangent retains the strict geometric surplus and the
logarithmic derivative of the same physical odd width. -/
theorem lastWord_early_charge_lower {s a b y f u v E k : ℝ}
    (hsa : s < a) (hab : a < b) (hby : b < y)
    (hub : u < b) (hbv : b < v) (hbf : b < f)
    (hE : ((y - a) * (y - s)) / ((b - a) * (b - s)) < E)
    (hjet : lastWordOddWindowSlope u v b / (2 * lastWordOddWindow u v b) =
      1 / (b - a) + 1 / (b - s) - 1 / (f - b) - k / 2) :
    (y - b) / ((b - a) * (b - s)) + 1 / (f - b) + k / 2 <
      lastWordEarlyCharge u v b y E := by
  have hba := sub_pos.mpr hab
  have hbs := sub_pos.mpr (hsa.trans hab)
  have h := div_lt_div_of_pos_right (sub_lt_sub_right hE 1) (sub_pos.mpr hby)
  have he : (((y - a) * (y - s)) / ((b - a) * (b - s)) - 1) / (y - b) =
      1 / (b - a) + 1 / (b - s) + (y - b) / ((b - a) * (b - s)) := by
    field_simp [hba.ne', hbs.ne', (sub_pos.mpr hby).ne']
    ring
  rw [he] at h
  unfold lastWordEarlyCharge
  rw [hjet]
  linarith only [h]

end SPR.N7
