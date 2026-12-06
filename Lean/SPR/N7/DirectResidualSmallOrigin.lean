import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The three residual root product at a small physical origin

The exact missing quadratic-width identity reduces the
coefficient constraints to one scalar decreasing expression.
The endpoint comparison is a polynomial with four signed
coefficients, each checked without numerical root isolation.
-/

namespace SPR.N7

/-- The residual-width test after eliminating the linear symmetric term. -/
noncomputable def directResidualTest (X A δ : ℝ) : ℝ :=
  (1 + δ) ^ 2 / δ - (X ^ 2 - 3 * A * X + 3 * A ^ 2) -
    δ * (X - 3 * A) ^ 2 / (1 - δ) ^ 2

/-- On the physical positive residual interval the left contribution
strictly decreases and the subtracted contribution is nondecreasing. -/
theorem directResidualTest_strictAntiOn (X A : ℝ) :
    StrictAntiOn (directResidualTest X A) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hprod : 0 < x * y := mul_pos hx.1 hy.1
  have hunit : x * y < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_right hx.2.le hy.1.le hy.2
  have hdiff : (1 + x) ^ 2 / x - (1 + y) ^ 2 / y =
      (y - x) * (1 / (x * y) - 1) := by
    field_simp [hx.1.ne', hy.1.ne']
    ring
  have hleft : (1 + y) ^ 2 / y < (1 + x) ^ 2 / x := by
    apply sub_pos.mp
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hxy) (sub_pos.mpr ((one_lt_div hprod).mpr hunit))
  have hxgap := sub_pos.mpr hx.2
  have hygap := sub_pos.mpr hy.2
  have hsmall : (1 - y) ^ 2 ≤ (1 - x) ^ 2 :=
    (sq_le_sq₀ hygap.le hxgap.le).mpr (sub_le_sub_left hxy.le 1)
  have hright : x * (X - 3 * A) ^ 2 / (1 - x) ^ 2 ≤
      y * (X - 3 * A) ^ 2 / (1 - y) ^ 2 :=
    (div_le_div_of_nonneg_left (mul_nonneg hx.1.le (sq_nonneg _))
      (sq_pos_of_pos hygap) hsmall).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy.le (sq_nonneg _))
        (sq_nonneg _))
  unfold directResidualTest
  linarith only [hleft, hright]

/-- The actual coefficient sign gives the nonnegative scalar test. -/
theorem directResidualTest_nonneg {X A δ σ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hσ : (1 - δ) * σ = δ * (X - 3 * A))
    (hwidth : 0 ≤ (1 + δ) ^ 2 - σ ^ 2 - δ * (X ^ 2 - 3 * A * X + 3 * A ^ 2)) :
    0 ≤ directResidualTest X A δ := by
  have hs : σ = δ * (X - 3 * A) / (1 - δ) := by
    apply (eq_div_iff (sub_pos.mpr hδ₁).ne').mpr
    exact (mul_comm _ _).trans hσ
  have he : δ * directResidualTest X A δ =
      (1 + δ) ^ 2 - σ ^ 2 - δ * (X ^ 2 - 3 * A * X + 3 * A ^ 2) := by
    unfold directResidualTest
    rw [hs]
    field_simp [(sub_pos.mpr hδ₁).ne', hδ.ne']
    ring
  rw [← he] at hwidth
  exact nonneg_of_mul_nonneg_right hwidth hδ

set_option maxHeartbeats 1800000 in
-- The positive factor is cleared before expanding the four coefficient terms.
/-- The exact comparison at the candidate product threshold. -/
theorem directResidualTest_small_identity {h r z : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hhr : h ^ 3 < r) (hz : 0 ≤ z)
    (heq : r * (1 + z) = h * (h ^ 2 + z)) :
    let b := h ^ 2
    let C := (b - 1) * (b + 1) * (b ^ 2 - 4 * b + 1)
    directResidualTest (1 / r - r) (1 / h - h) (h ^ 3 / r) *
      (h * r ^ 2 * (r - h ^ 3) ^ 2 * (1 + z) ^ 3) =
      (h - r) ^ 3 *
        (b ^ 2 * (b - 1) ^ 3 + b * C * z + (1 + b) * C * z ^ 2 + C * z ^ 3) := by
  have H : 0 < 1 + z := add_pos_of_pos_of_nonneg zero_lt_one hz
  have he : r = h * (h ^ 2 + z) / (1 + z) := (eq_div_iff H.ne').mpr heq
  have hd : 0 < r - h ^ 3 := sub_pos.mpr hhr
  dsimp only
  unfold directResidualTest
  have hd' : 1 - h ^ 3 / r = (r - h ^ 3) / r := by
    field_simp [hr.ne']
  rw [hd']
  field_simp [hh.ne', hr.ne', hd.ne']
  rw [he]
  field_simp [H.ne']
  ring

/-- The missing quadratic width forces the strict residual root product
when the squared physical origin parameter is below the small threshold. -/
theorem directResidual_small_product {h r δ σ : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hr : 0 < r) (hrh : r < h)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hsmall : h ^ 2 ≤ 2 - Real.sqrt 3)
    (hs : (1 - δ) * σ = δ * ((1 / r - r) - 3 * (1 / h - h)))
    (hwidth : 0 ≤ (1 + δ) ^ 2 - σ ^ 2 -
      δ * ((1 / r - r) ^ 2 - 3 * (1 / h - h) * (1 / r - r) + 3 * (1 / h - h) ^ 2)) :
    r * δ < h ^ 3 := by
  by_cases hhr : r ≤ h ^ 3
  · exact ((mul_lt_mul_of_pos_left hδ₁ hr).trans_le (by simpa using hhr))
  have hhr' : h ^ 3 < r := lt_of_not_ge hhr
  let z := (r - h ^ 3) / (h - r)
  have hz : 0 < z := div_pos (sub_pos.mpr hhr') (sub_pos.mpr hrh)
  have hrel : r * (1 + z) = h * (h ^ 2 + z) := by
    have hzscale := div_mul_cancel₀ (r - h ^ 3) (sub_pos.mpr hrh).ne'
    change z * (h - r) = _ at hzscale
    linear_combination -hzscale
  have hcompare := directResidualTest_small_identity hh hr hhr' hz.le hrel
  let b := h ^ 2
  let C := (b - 1) * (b + 1) * (b ^ 2 - 4 * b + 1)
  have hb : 0 < b := sq_pos_of_pos hh
  have hb₁ : b < 1 := by simpa only [one_pow] using (sq_lt_sq₀ hh.le zero_le_one).mpr hh₁
  have hpoly : 0 ≤ b ^ 2 - 4 * b + 1 := by
    have hl : Real.sqrt 3 ≤ 2 - b := by change b ≤ 2 - Real.sqrt 3 at hsmall; linarith
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _ ) hl 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
    nlinarith only [h]
  have hC : C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb₁.le) (add_nonneg hb.le zero_le_one)) hpoly
  have hc₀ : b ^ 2 * (b - 1) ^ 3 < 0 := by
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hb)
      (by have hs := sub_neg.mpr hb₁; nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs.ne) hs])
  have hc₁ := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le hC) hz.le
  have hc₂ := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (add_nonneg zero_le_one hb.le) hC) (sq_nonneg z)
  have hc₃ := mul_nonpos_of_nonpos_of_nonneg hC (pow_nonneg hz.le 3)
  have htest : directResidualTest (1 / r - r) (1 / h - h) (h ^ 3 / r) < 0 := by
    apply neg_of_mul_neg_left _ (by positivity : 0 ≤ h * r ^ 2 * (r - h ^ 3) ^ 2 * (1 + z) ^ 3)
    rw [hcompare]
    exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hrh) 3) (by
      change b ^ 2 * (b - 1) ^ 3 + b * C * z + (1 + b) * C * z ^ 2 + C * z ^ 3 < 0
      linarith only [hc₀, hc₁, hc₂, hc₃])
  have htest₀ := directResidualTest_nonneg hδ hδ₁ hs hwidth
  have hbound : δ < h ^ 3 / r := by
    by_contra! hn
    have hcoord : h ^ 3 / r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (pow_pos hh _) hr, (div_lt_one hr).mpr hhr'⟩
    have hn := (directResidualTest_strictAntiOn (1 / r - r) (1 / h - h)).antitoneOn
      hcoord ⟨hδ, hδ₁⟩ hn
    exact (not_le_of_gt htest) (htest₀.trans hn)
  simpa only [mul_comm r δ] using (lt_div_iff₀ hr).mp hbound

end SPR.N7
