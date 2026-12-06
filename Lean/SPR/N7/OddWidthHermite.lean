import SPR.N7.Widths

/-!
# Two-contact data of the ordinary odd width

For the actual quadratic-or-lower odd width, the two-contact Hermite
remainder is its quadratic coefficient times the squared gap. This
coefficient is bounded above by the late width after division by the
two earlier factors.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The actual odd width has nonnegative derivative on the nonnegative axis. -/
theorem oddWidth_derivative_nonneg (K : Box 7) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (oddWidth K).derivative.eval a := by
  simp [oddWidth, derivative_add, derivative_mul, derivative_pow]
  nlinarith only [width_nonneg K 3, mul_nonneg (width_nonneg K 5) ha]

/-- The exact two-contact Hermite remainder for the ordinary odd width. -/
theorem oddWidth_hermite_remainder (K : Box 7) (a b : ℝ) :
    (oddWidth K).eval b - (oddWidth K).eval a - (b - a) * (oddWidth K).derivative.eval a =
      width K 5 * (b - a) ^ 2 := by
  simp [oddWidth, derivative_add, derivative_mul, derivative_pow]
  ring

/-- The late width divided by two earlier factors pays at least the
quadratic coefficient, including when that coefficient vanishes. -/
theorem oddWidth_late_ratio_ge_quadratic (K : Box 7) {u v z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huz : u < z) (hvz : v < z) :
    width K 5 ≤ (oddWidth K).eval z / ((z - u) * (z - v)) := by
  have hz := hv.trans_lt hvz
  have hp : 0 < (z - u) * (z - v) := mul_pos (sub_pos.mpr huz) (sub_pos.mpr hvz)
  apply (le_div_iff₀ hp).mpr
  have hprod : (z - u) * (z - v) ≤ z ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (sub_le_self _ hu) (sub_le_self _ hv) (sub_nonneg.mpr hvz.le) hz.le
  calc
    width K 5 * ((z - u) * (z - v)) ≤ width K 5 * z ^ 2 :=
      mul_le_mul_of_nonneg_left hprod (width_nonneg K 5)
    _ ≤ (oddWidth K).eval z := by
      simp only [oddWidth, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      linarith only [width_nonneg K 1, mul_nonneg (width_nonneg K 3) hz.le]

/-- Beyond both earlier contacts, dividing the ordinary odd width by their
two linear factors gives an antitone function. -/
theorem oddWidth_late_ratio_antitone (K : Box 7) {u v z w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huz : u < z) (hvz : v < z) (hzw : z ≤ w) :
    (oddWidth K).eval w / ((w - u) * (w - v)) ≤ (oddWidth K).eval z / ((z - u) * (z - v)) := by
  have hz := hv.trans_lt hvz
  have hw := hz.trans_le hzw
  have fact {t : ℝ} (ht : 0 < t) (hut : u < t) (hvt : v < t) :
      (oddWidth K).eval t / ((t - u) * (t - v)) =
        ((oddWidth K).eval t / t^2) / ((1 - u / t) * (1 - v / t)) := by
    have hdiv₁ : 1 - u / t = (t - u) / t := by rw [sub_div, div_self ht.ne']
    have hdiv₂ : 1 - v / t = (t - v) / t := by rw [sub_div, div_self ht.ne']
    rw [hdiv₁, hdiv₂]
    field_simp [ht.ne', sub_ne_zero.mpr hut.ne.symm, sub_ne_zero.mpr hvt.ne.symm]
  rw [fact hz huz hvz, fact hw (huz.trans_le hzw) (hvz.trans_le hzw)]
  have hu₀ : 0 < 1 - u / z := sub_pos.mpr ((div_lt_one hz).mpr huz)
  have hv₀ : 0 < 1 - v / z := sub_pos.mpr ((div_lt_one hz).mpr hvz)
  have hu_le : 1 - u / z ≤ 1 - u / w :=
    sub_le_sub_left (div_le_div_of_nonneg_left hu hz hzw) _
  have hv_le : 1 - v / z ≤ 1 - v / w :=
    sub_le_sub_left (div_le_div_of_nonneg_left hv hz hzw) _
  have hp := mul_le_mul hu_le hv_le hv₀.le (hu₀.le.trans hu_le)
  have hpos := mul_pos hu₀ hv₀
  have hwpos : 0 ≤ (oddWidth K).eval w := by
    simp only [oddWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    exact add_nonneg (add_nonneg (width_nonneg K 1) (mul_nonneg (width_nonneg K 3) hw.le))
      (mul_nonneg (width_nonneg K 5) (sq_nonneg _))
  exact (div_le_div_of_nonneg_left (div_nonneg hwpos (sq_nonneg _)) hpos hp).trans
    (div_le_div_of_nonneg_right (oddWidth_div_sq_antitone K hz hzw) hpos.le)

end SPR.N7
