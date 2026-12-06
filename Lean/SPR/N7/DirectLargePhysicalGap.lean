import SPR.N7.LastWordFlatHeights

/-!
# The actual third price bounds the physical origin term

The same three positive poles give the first affine distance and its
strictly positive second divided difference. The third lower-source
price then controls the physical origin in the late budget.
-/

namespace SPR.N7

/-- The exact third price at three genuine pole heights. -/
theorem directLast_third_price_formula {x y z e f : ℝ} {S : ℝ → ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    let m := (S y - S x) / (y - x)
    let j := ((S z - S y) / (z - y) - m) / (z - x)
    lastWordDD x y z (fun t ↦ (f - t) * (e - t) * S t / t) =
      m + (S y - m * y) * f * e / (x * y * z) + j * (f - z) * (e - z) / z := by
  let m := (S y - S x) / (y - x)
  let j := ((S z - S y) / (z - y) - m) / (z - x)
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hzx := hxy.trans hyz
  rw [lastWordDD_secants hxy hyz]
  dsimp only [m, j]
  field_simp [hx.ne', hy.ne', hz.ne', (sub_pos.mpr hxy).ne', (sub_pos.mpr hyz).ne',
    (sub_pos.mpr hzx).ne', (sub_pos.mpr hxy).ne, (sub_pos.mpr hyz).ne, (sub_pos.mpr hzx).ne] <;> ring

/-- In the same original physical coordinate the early residue price
bounds the factor multiplying the late deficit. -/
theorem directLast_third_price_origin_bound {x y d e z f : ℝ} {S : ℝ → ℝ}
    (hx : 0 < x) (hxy : x < y) (hyd : y < d) (hde : d < e) (hez : e < z) (hzf : z < f)
    (hSx : 0 < S x) (hSy : 0 < S y) (hSxy : S x < S y)
    (hj : (S y - S x) / (y - x) ≤ (S z - S y) / (z - y))
    (hthird : 0 < lastWordDD x y z (fun t ↦ (f - t) * (e - t) * S t / t)) :
    let w := (d - y) / (y - x)
    let r := S x / S y
    let k₂ := r * (1 + 1 / w)
    k₂ < 1 → y / (y - x) < 1 / (1 - k₂) := by
  let w := (d - y) / (y - x)
  let r := S x / S y
  let k₂ := r * (1 + 1 / w)
  let m := (S y - S x) / (y - x)
  let j := ((S z - S y) / (z - y) - m) / (z - x)
  let H := S y - m * y
  change k₂ < 1 → y / (y - x) < 1 / (1 - k₂)
  intro hk
  have hy := hx.trans hxy
  have hyd' := sub_pos.mpr hyd
  have hye := hyd.trans hde
  have he := hy.trans hye
  have hz := he.trans hez
  have hf := hz.trans hzf
  have hw : 0 < w := div_pos hyd' (sub_pos.mpr hxy)
  have hm : 0 < m := div_pos (sub_pos.mpr hSxy) (sub_pos.mpr hxy)
  have hj' : 0 ≤ j := div_nonneg (sub_nonneg.mpr hj) (sub_pos.mpr (hxy.trans (hye.trans hez))).le
  have hsign : j * (f - z) * (e - z) / z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hj' (sub_pos.mpr hzf).le) (sub_nonpos.mpr hez.le)) hz.le
  rw [directLast_third_price_formula hx hxy (hye.trans hez)] at hthird
  have hbound : -(m * x * y * z / (f * e)) < H := by
    have hS : 0 < m + H * f * e / (x * y * z) := by linarith only [hthird, hsign]
    have hpos : -(m * (x * y * z)) < H * (f * e) := by
      have he := (lt_div_iff₀ (show 0 < x * y * z by positivity)).mp
        (show -m < H * f * e / (x * y * z) by linarith only [hS])
      linarith only [he]
    have hdiv := (div_lt_iff₀ (show 0 < f * e by positivity)).mpr hpos
    simpa only [neg_div, mul_assoc] using hdiv
  have hbound' : -(m * x * y / e) < H := by
    apply lt_trans _ hbound
    rw [neg_lt_neg_iff]
    apply (div_lt_div_iff₀ (show 0 < f * e by positivity) he).mpr
    nlinarith only [mul_pos (mul_pos (mul_pos (mul_pos hm hx) hy) he) (sub_pos.mpr hzf)]
  have hB₁ : m - S x / (e - y) < S y / y := by
    have hden : 0 < e - y := sub_pos.mpr hye
    have hm' : m * (y - x) = S y - S x := div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'
    have hh := (div_lt_iff₀ he).mp (show -(m * x * y) / e < H by simpa only [neg_div] using hbound')
    unfold H at hh
    apply (lt_div_iff₀ hy).mpr
    have hh' : (m * (e - y) - S x) * y < S y * (e - y) := by
      linear_combination hh - y * hm'
    have hleft : (m - S x / (e - y)) * y * (e - y) = (m * (e - y) - S x) * y := by
      field_simp [hden.ne'] <;> ring
    exact lt_of_mul_lt_mul_right (hleft.symm ▸ hh') hden.le
  have hB₂ : m - S x / (d - y) < S y / y := by
    exact lt_of_le_of_lt (sub_le_sub_left (div_le_div_of_nonneg_left hSx.le hyd'
      (sub_le_sub_right hde.le _)) m) hB₁
  have hRead : (m - S x / (d - y)) * ((y - x) / S y) = 1 - k₂ := by
    unfold m k₂ w r
    field_simp [(sub_pos.mpr hxy).ne', hyd'.ne', hSy.ne'] <;> ring
  have hp := mul_lt_mul_of_pos_right hB₂ (div_pos (sub_pos.mpr hxy) hSy)
  rw [hRead] at hp
  have hc : S y / y * ((y - x) / S y) = (y - x) / y := by field_simp [hSy.ne', hy.ne']
  rw [hc] at hp
  apply (lt_div_iff₀ (sub_pos.mpr hk)).mpr
  have hcross := (lt_div_iff₀ hy).mp hp
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (sub_pos.mpr hxy)).mpr
  simpa only [mul_div_assoc, mul_comm, mul_one, one_mul] using hcross

end SPR.N7
