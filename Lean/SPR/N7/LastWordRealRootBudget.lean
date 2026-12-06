import Mathlib.Tactic

/-!
# The two early prices rule out the factored real square

The true lower polynomial has three reference poles. The same
residual root determines the second value of the quotient J.
An ordinary width on either forced face gives an incompatible
upper bound for that quotient.
-/

namespace SPR.N7

/-- The quotient of the two factors of the real-square spectrum. -/
noncomputable def lastWordRootQuotient (θ α p s d t : ℝ) : ℝ :=
  θ * (t + α) * (t - p) / (t ^ 2 + s * t + d)

/-- The zero constant width puts the quotient strictly below
one at the first actual early root. -/
theorem lastWord_rootQuotient_constant {θ p s d a : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hp : 0 < p) (ha : p < a) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    lastWordRootQuotient θ 0 p s d a < 1 := by
  have ha₀ := hp.trans ha
  have hA : 0 < a ^ 2 + s * a + d :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha₀)
      (mul_nonneg hs ha₀.le)) hd
  unfold lastWordRootQuotient
  apply (div_lt_iff₀ hA).mpr
  have hlt := mul_lt_mul_of_pos_right hθ₁ (mul_pos ha₀ (sub_pos.mpr ha))
  have hpay := mul_pos ha₀ hp
  have hrest := mul_nonneg hs ha₀.le
  nlinarith only [hlt, hpay, hrest, hd]

/-- The zero quadratic width bounds the same quotient uniformly
on the entire half-line past the first reference pole. -/
theorem lastWord_rootQuotient_quadratic {θ α p d t : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hα : 0 ≤ α) (hp : 0 < p) (ht : p < t)
    (hd : α ^ 2 ≤ d) :
    lastWordRootQuotient θ α p (-α) d t < 3 * (1 - p / t) := by
  have ht₀ := hp.trans ht
  have hA : 0 < t ^ 2 + -α * t + d := by
    nlinarith only [hd, sq_nonneg (t - α), sq_pos_of_pos ht₀, sq_nonneg α]
  have hmain : t * (t + α) < 3 * (t ^ 2 + -α * t + d) := by
    by_cases hα₀ : α = 0
    · rw [hα₀] at hd ⊢
      nlinarith only [hd, sq_pos_of_pos ht₀]
    · nlinarith only [hd, sq_nonneg (t - α), sq_pos_of_ne_zero hα₀]
  have hg := mul_lt_mul_of_pos_right hθ₁ (add_pos_of_pos_of_nonneg ht₀ hα)
  have hp₁ := sub_pos.mpr ht
  unfold lastWordRootQuotient
  rw [show 3 * (1 - p / t) = 3 * (t - p) / t by field_simp [ht₀.ne']]
  apply (div_lt_div_iff₀ hA ht₀).mpr
  have hlt : t * (θ * (t + α)) < 3 * (t ^ 2 + -α * t + d) :=
    (mul_lt_mul_of_pos_left (by simpa only [one_mul] using hg) ht₀).trans hmain
  nlinarith only [mul_lt_mul_of_pos_right hlt hp₁]

/-- The positive actual second divided difference forces the
quotient to exceed three at the very same real residual root. -/
theorem lastWord_realRoot_late_price {p q w a r J : ℝ}
    (hp : 0 < p) (ha : p < a) (haq : a < q) (hqr : q < r) (hrw : r < w)
    (hpa : p / a < 2 / 3) (hJ : J = (w - r) / (r - q))
    (hprice : a * r * (w - p) * (w - q) < 2 * p * q * (w - r) * (w - a)) :
    3 < J := by
  have hq := (hp.trans ha).trans haq
  have hw := hq.trans (hqr.trans hrw)
  have hJ₀ : 0 < J := by rw [hJ]; exact div_pos (sub_pos.mpr hrw) (sub_pos.mpr hqr)
  have hjp : J * (r - q) = w - r := (eq_div_iff (sub_pos.mpr hqr).ne').mp hJ
  have hr : (1 + J) * r = w + J * q := by linear_combination hjp
  have hw' : (1 + J) * (w - r) = J * (w - q) := by linear_combination -hr
  have hfee := mul_lt_mul_of_pos_left hprice (add_pos zero_lt_one hJ₀)
  have hfee' : a * (w + J * q) * (w - p) * (w - q) <
      2 * p * q * (J * (w - q)) * (w - a) := by
    calc
      _ = (1 + J) * (a * r * (w - p) * (w - q)) := by rw [← hr]; ring
      _ < (1 + J) * (2 * p * q * (w - r) * (w - a)) := hfee
      _ = _ := by rw [← hw']; ring
  have hfee'' : a * (w + J * q) * (w - p) < 2 * p * q * J * (w - a) := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (hqr.trans hrw).le)
    nlinarith only [hfee']
  let D := w * (2 * p - a) - a * p
  have hbound : a * w * (w - p) < J * q * D := by
    unfold D
    nlinarith only [hfee'']
  have hpos : 0 < a * w * (w - p) :=
    mul_pos (mul_pos (hp.trans ha) hw) (sub_pos.mpr (ha.trans (haq.trans (hqr.trans hrw))))
  have hD : 0 < D := pos_of_mul_pos_right (hpos.trans hbound) (mul_nonneg hJ₀.le hq.le)
  have hA : 0 < 2 * p - a := by
    apply pos_of_mul_pos_left _ hw.le
    change 0 < w * (2 * p - a) - a * p at hD
    nlinarith only [hD, mul_pos (hp.trans ha) hp]
  have hD' : D < (w - p) * (2 * p - a) := by
    unfold D
    nlinarith only [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp) (sub_pos.mpr ha)]
  have hstrict' :
      J * q * D < J * w * ((w - p) * (2 * p - a)) := by
    rw [mul_assoc J q D, mul_assoc J w]
    apply mul_lt_mul_of_pos_left _ hJ₀
    exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (hqr.trans hrw).le hD' hq
      (hD.le.trans hD'.le)
  have hcancel : a < J * (2 * p - a) := by
    have hwp : 0 < w * (w - p) :=
      mul_pos hw (sub_pos.mpr (ha.trans (haq.trans (hqr.trans hrw))))
    apply lt_of_mul_lt_mul_right _ hwp.le
    nlinarith only [hbound.trans hstrict']
  have hpa' : 3 * p < 2 * a := by
    have h := (div_lt_iff₀ (hp.trans ha)).mp hpa
    linarith only [h]
  by_contra! hJ₃
  have hle := mul_le_mul_of_nonneg_right hJ₃ hA.le
  linarith only [hcancel, hle, hpa']

/-- On the zero quadratic width face, the real-root price at
the first early contact and the same residual root are incompatible. -/
theorem lastWord_quadratic_realRoot_impossible {θ α p q w a r d : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hα : 0 ≤ α) (hp : 0 < p) (ha : p < a)
    (haq : a < q) (hqr : q < r) (hrw : r < w) (hd : α ^ 2 ≤ d)
    (hEarly : lastWordRootQuotient θ α p (-α) d a = (w - a) / (q - a))
    (hLate : lastWordRootQuotient θ α p (-α) d r = (w - r) / (r - q))
    (hprice : a * r * (w - p) * (w - q) < 2 * p * q * (w - r) * (w - a)) : False := by
  have hE := lastWord_rootQuotient_quadratic hθ hθ₁ hα hp ha hd
  rw [hEarly] at hE
  have hratio : 1 < (w - a) / (q - a) :=
    (one_lt_div (sub_pos.mpr haq)).mpr (sub_lt_sub_right (hqr.trans hrw) _)
  have hpa : p / a < 2 / 3 := by linarith only [hratio.trans hE]
  have hlarge := lastWord_realRoot_late_price hp ha haq hqr hrw hpa hLate hprice
  have hsmall := lastWord_rootQuotient_quadratic hθ hθ₁ hα hp
    (ha.trans (haq.trans hqr)) hd
  have hpos := div_pos hp (hp.trans (ha.trans (haq.trans hqr)))
  linarith only [hlarge, hsmall, hpos]

end SPR.N7
