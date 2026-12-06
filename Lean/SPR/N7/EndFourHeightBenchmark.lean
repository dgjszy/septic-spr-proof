import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Eliminating the first source root from the growth price

The three reference terms at zero, u, and v have two positive
denominators and one negative denominator. Completing one square
turns their strict comparison into the square-root benchmark.
-/

namespace SPR.N7

/-- The strict three-pole sum implies the square-root benchmark, for
every physical first source root between zero and the first pole. -/
theorem fourHeight_price_of_signed_sum {f u v z₀ z₁ z₂ : ℝ}
    (hf : 0 < f) (hfu : f < u) (huv : u < v)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hsum : z₀ / (u * v * f) + z₁ / (u * (v - u) * (u - f)) -
      z₂ / (v * (v - u) * (v - f)) < 0) :
    (v - u) * Real.sqrt z₀ + v * Real.sqrt z₁ < u * Real.sqrt z₂ := by
  let A := Real.sqrt z₀
  let B := Real.sqrt z₁
  let C := Real.sqrt z₂
  have hu := hf.trans hfu
  have hv := hu.trans huv
  have huf := sub_pos.mpr hfu
  have hvu := sub_pos.mpr huv
  have hvf := sub_pos.mpr (hfu.trans huv)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = z₀ := Real.sq_sqrt hz₀
  have hB2 : B ^ 2 = z₁ := Real.sq_sqrt hz₁
  have hC2 : C ^ 2 = z₂ := Real.sq_sqrt hz₂
  let L := u * (v - u) * (v - f) * z₀ / f + u * v * (v - f) * z₁ / (u - f)
  have hL : L < u ^ 2 * z₂ := by
    have hp : 0 < u ^ 2 * v * (v - u) * (v - f) :=
      mul_pos (mul_pos (mul_pos (pow_pos hu 2) hv) hvu) hvf
    apply sub_neg.mp
    calc
      L - u ^ 2 * z₂ = (z₀ / (u * v * f) + z₁ / (u * (v - u) * (u - f)) -
          z₂ / (v * (v - u) * (v - f))) * (u ^ 2 * v * (v - u) * (v - f)) := by
        unfold L
        field_simp [hf.ne', hu.ne', hv.ne', hvu.ne', hvf.ne', huf.ne']
      _ < 0 := mul_neg_of_neg_of_pos hsum hp
  have hgap : L - ((v - u) * A + v * B) ^ 2 =
      v * (v - u) * (((u - f) * A - f * B) ^ 2 / (f * (u - f))) := by
    unfold L
    rw [← hA2, ← hB2]
    field_simp [hf.ne', huf.ne']
    ring
  have hL' : ((v - u) * A + v * B) ^ 2 ≤ L := by
    apply sub_nonneg.mp
    rw [hgap]
    exact mul_nonneg (mul_nonneg hv.le hvu.le)
      (div_nonneg (sq_nonneg _) (mul_nonneg hf.le huf.le))
  have hs : ((v - u) * A + v * B) ^ 2 < (u * C) ^ 2 := by
    rw [mul_pow, hC2]
    exact hL'.trans_lt hL
  exact (sq_lt_sq₀ (add_nonneg (mul_nonneg hvu.le hA) (mul_nonneg hv.le hB))
    (mul_nonneg hu.le hC)).mp hs

end SPR.N7

/-!
# Comparing the actual source roots with their contact endpoints

The ratio of the two chord factors at an early pole is strictly
larger than at the late pole. Thus the strict three-pole sum for
the same actual source roots implies the undiscounted price.
-/

namespace SPR.N7

/-- The ratio of endpoint to actual source factors at a reference pole. -/
noncomputable def growthRootDiscount (j m c s t : ℝ) : ℝ :=
  (m - t) / (j - t) * ((c - t) / (s - t))

/-- At the late reference pole the discount is strictly positive. -/
theorem growthRootDiscount_late_pos {j m c s v : ℝ}
    (hjm : j < m) (hmv : m < v) (hvc : v < c) (hcs : c < s) :
    0 < growthRootDiscount j m c s v := by
  exact mul_pos
    (div_pos_of_neg_of_neg (sub_neg.mpr hmv) (sub_neg.mpr (hjm.trans hmv)))
    (div_pos (sub_pos.mpr hvc) (sub_pos.mpr (hvc.trans hcs)))

/-- The two actual open source-root intervals give an early discount
strictly larger than the late discount. -/
theorem growthRootDiscount_early_gt {j m c s p v : ℝ}
    (hpj : p < j) (hjm : j < m) (hmv : m < v) (hvc : v < c) (hcs : c < s) :
    growthRootDiscount j m c s v < growthRootDiscount j m c s p := by
  have hpv := hpj.trans (hjm.trans hmv)
  have ha : 1 < (m - p) / (j - p) := by
    apply (lt_div_iff₀ (sub_pos.mpr hpj)).mpr
    linarith only [hjm]
  have hb : (m - v) / (j - v) < 1 := by
    apply (div_lt_iff_of_neg (sub_neg.mpr (hjm.trans hmv))).mpr
    linarith only [hjm]
  have hbp : 0 < (m - v) / (j - v) :=
    div_pos_of_neg_of_neg (sub_neg.mpr hmv) (sub_neg.mpr (hjm.trans hmv))
  have hc : (c - v) / (s - v) < (c - p) / (s - p) := by
    apply (div_lt_div_iff₀ (sub_pos.mpr (hvc.trans hcs))
      (sub_pos.mpr ((hpv.trans hvc).trans hcs))).mpr
    nlinarith only [mul_pos (sub_pos.mpr hpv) (sub_pos.mpr hcs)]
  have hcp : 0 < (c - p) / (s - p) :=
    div_pos (sub_pos.mpr (hpv.trans hvc)) (sub_pos.mpr ((hpv.trans hvc).trans hcs))
  unfold growthRootDiscount
  exact (mul_lt_mul_of_pos_left hc hbp).trans (mul_lt_mul_of_pos_right (hb.trans ha) hcp)

/-- Removing larger positive factors on the first two positive terms
preserves strict negativity of the undiscounted sum. -/
theorem undiscount_three_term_price {a b c r₀ r₁ r₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr₂ : 0 < r₂)
    (h₀ : r₂ ≤ r₀) (h₁ : r₂ ≤ r₁) (hprice : r₀ * a + r₁ * b - r₂ * c < 0) :
    a + b - c < 0 := by
  have hbound : r₂ * (a + b - c) ≤ r₀ * a + r₁ * b - r₂ * c := by
    rw [mul_sub, mul_add]
    exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_right h₀ ha)
      (mul_le_mul_of_nonneg_right h₁ hb)) _
  exact neg_of_mul_neg_right (hbound.trans_lt hprice) hr₂.le

end SPR.N7
