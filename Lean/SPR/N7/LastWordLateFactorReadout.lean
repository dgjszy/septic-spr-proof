import SPR.N7.LastWordLateJet

/-!
# Exact regrouping of the actual late upper factor

The one late factor contains the two real distances, the source
change and the normalized height change. Expanding the two distance
increments retains their strictly positive cross term.
-/

namespace SPR.N7

/-- The exact late spectral expression gives the two source and height factors. -/
theorem lastWord_late_factor_product {o x s a y c d e z f α β Sy κ : ℝ}
    (hox : o < x) (hxs : x < s) (hsa : s < a) (hay : a < y) (hyc : y < c)
    (hcd : c < d) (hde : d < e) (hez : e < z) (hzf : z < f)
    (hSy : 0 < Sy) (hβ : 0 < β) (hκ : 0 < κ)
    (hY : (y - s) * (y - a) * (f - y) = (d - y) * (e - y) * Sy)
    (hSy₂ : Sy ^ 2 = κ * lastWordLateDistanceSq α β y) :
    let I := lastWordLateDistanceSq α β
    let H := lastWordLateHeight o x s a α β
    let Sc := κ * I c / ((c - s) * (c - a) * (f - c) / ((d - c) * (e - c)))
    let A := (d - y) / (d - c) * ((e - y) / (e - c))
    let Z := (z - y) * (f - c) / ((z - c) * (f - y))
    lastWordLateFactor o x z c y Sc Sy = A * (Z * (H c / H y)) := by
  let I := lastWordLateDistanceSq α β
  let H := lastWordLateHeight o x s a α β
  let Sc := κ * I c / ((c - s) * (c - a) * (f - c) / ((d - c) * (e - c)))
  let A := (d - y) / (d - c) * ((e - y) / (e - c))
  let Z := (z - y) * (f - c) / ((z - c) * (f - y))
  have hxy := (hxs.trans hsa).trans hay
  have hyz := hyc.trans (hcd.trans (hde.trans hez))
  have hyf := hyz.trans hzf
  have hxc := hxy.trans hyc
  have hcz := hcd.trans (hde.trans hez)
  have hyD := sub_pos.mpr (hyc.trans hcd)
  have hyE := sub_pos.mpr (hyc.trans (hcd.trans hde))
  have hcD := sub_pos.mpr hcd
  have hcE := sub_pos.mpr (hcd.trans hde)
  have hI (t : ℝ) : 0 < I t := by unfold I lastWordLateDistanceSq; positivity
  have hH (t : ℝ) (ht : a < t) : 0 < H t := by
    unfold H lastWordLateHeight
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr ((hox.trans (hxs.trans hsa)).trans ht))
      (sub_pos.mpr (hsa.trans ht))) (sub_pos.mpr ht))
      (mul_pos (sub_pos.mpr ((hxs.trans hsa).trans ht)) (hI t))
  have hP : 0 < (c - s) * (c - a) * (f - c) :=
    mul_pos (mul_pos (sub_pos.mpr (hsa.trans (hay.trans hyc))) (sub_pos.mpr (hay.trans hyc)))
      (sub_pos.mpr (hcz.trans hzf))
  have hS : Sc = κ * I c * ((d - c) * (e - c)) / ((c - s) * (c - a) * (f - c)) := by
    unfold Sc
    rw [div_div_eq_mul_div]
  have hE : lastWordLateFactor o x z c y Sc Sy =
      (c - o) * (y - x) * (z - y) * Sy * ((c - s) * (c - a) * (f - c)) /
      ((y - o) * (c - x) * (z - c) * (κ * I c) * ((d - c) * (e - c))) := by
    rw [hS]
    unfold lastWordLateFactor lastWordOuterWindow
    field_simp [hP.ne', hκ.ne', (hI c).ne', hcD.ne', hcE.ne', (sub_pos.mpr (hox.trans hxy)).ne',
      (sub_pos.mpr hxc).ne', (sub_pos.mpr hcz).ne'] <;> ring
  have hHy : H y = κ * (y - o) * (d - y) * (e - y) / ((y - x) * (f - y) * Sy) := by
    unfold H lastWordLateHeight
    have hi : I y = Sy ^ 2 / κ := (eq_div_iff hκ.ne').mpr (by
      linear_combination -hSy₂)
    change _ / ((y - x) * I y) = _
    rw [hi]
    have hy₀ : (y - s) * (y - a) = (d - y) * (e - y) * Sy / (f - y) :=
      (eq_div_iff (sub_pos.mpr hyf).ne').mpr hY
    rw [mul_assoc, hy₀]
    field_simp [hκ.ne', hSy.ne', (sub_pos.mpr hxy).ne', (sub_pos.mpr hyf).ne'] <;> ring
  change lastWordLateFactor o x z c y Sc Sy = A * (Z * (H c / H y))
  rw [hE, hHy]
  change _ = A * (Z * (((c - o) * (c - s) * (c - a) / ((c - x) * I c)) /
    (κ * (y - o) * (d - y) * (e - y) / ((y - x) * (f - y) * Sy))))
  unfold A Z
  field_simp [hκ.ne', (hI c).ne', hcD.ne', hcE.ne', (sub_pos.mpr (hox.trans hxy)).ne',
    (sub_pos.mpr hxc).ne', (sub_pos.mpr hcz).ne', (sub_pos.mpr hyf).ne',
    (sub_pos.mpr hxy).ne', hyD.ne', hyE.ne', hSy.ne'] <;> ring

/-- The exact late jet preserves the mixed distance increment. -/
theorem lastWord_late_charge_exact {o y c d e Z Hy Hc j R E M : ℝ}
    {u v : ℝ}
    (hoc : o < c) (hyc : y < c) (hcd : c < d) (hde : d < e)
    (hM : M = lastWordLateCharge u v c y E)
    (hE : E = (d - y) / (d - c) * ((e - y) / (e - c)) * (Z * (Hc / Hy)))
    (hjet : lastWordOddWindowSlope u v c / (2 * lastWordOddWindow u v c) =
      -1 / (d - c) - 1 / (e - c) + R - (1 + j) / (2 * (c - o))) :
    let A := (d - y) / (d - c) * ((e - y) / (e - c))
    M = A * (Z * (Hc / Hy) - 1) / (c - y) +
      (c - y) / ((d - c) * (e - c)) + ((c - o) * R) / (c - o) -
        (1 + j) / (2 * (c - o)) := by
  let A := (d - y) / (d - c) * ((e - y) / (e - c))
  have hA : (A - 1) / (c - y) =
      1 / (d - c) + 1 / (e - c) + (c - y) / ((d - c) * (e - c)) := by
    unfold A
    field_simp [(sub_pos.mpr hyc).ne', (sub_pos.mpr hcd).ne',
      (sub_pos.mpr (hcd.trans hde)).ne']
    ring
  have hR : (c - o) * R / (c - o) = R := by
    rw [mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr hoc).ne']
  change M = A * (Z * (Hc / Hy) - 1) / (c - y) + _ + _ - _
  rw [hM, lastWordLateCharge, hjet, hR]
  change (E - 1) / (c - y) + _ = _
  rw [show E = A * (Z * (Hc / Hy)) from hE]
  have he : (A * (Z * (Hc / Hy)) - 1) / (c - y) =
      A * (Z * (Hc / Hy) - 1) / (c - y) + (A - 1) / (c - y) := by ring
  rw [he, hA]
  ring

end SPR.N7
