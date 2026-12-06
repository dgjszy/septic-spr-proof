import SPR.N7.LastWordZeroConstantModulus
import SPR.N7.DirectPhysicalOriginMap

/-!
# The same small quadratic pair in the flat sheet

The affine direction keeps both ordinary factors with a common
positive scale. The transformed constant and first coefficient are
nonnegative on the physical branch, including both zero cases.
-/

namespace SPR.N7

open Set

/-- The common denominator of the two transformed pair coefficients. -/
noncomputable def zeroConstantPairScale (h s d : ℝ) : ℝ := 1 - s * h + d * h ^ 2

/-- The denominator stays strictly positive when the physical root
bound picks the small branch. -/
theorem zeroConstantPairScale_pos {h s d : ℝ} (hh : 0 < h) (hs : s ≤ 0) (hd : 0 ≤ d) :
    0 < zeroConstantPairScale h s d := by
  unfold zeroConstantPairScale
  linarith only [mul_nonpos_of_nonpos_of_nonneg hs hh.le, mul_nonneg hd (sq_nonneg h)]

/-- The true two quadratics use one shared homogeneous multiplier. -/
theorem zeroConstantPair_homogeneous {h s d : ℝ} (hh : 0 < h) (hs : s ≤ 0) (hd : 0 ≤ d)
    (q : ℝ) :
    let L := q + h
    let M := 1 - h * q
    let K := zeroConstantPairScale h s d
    let S := (directPhysicalPair h s d).1
    let D := (directPhysicalPair h s d).2
    L ^ 2 + s * L * M + d * M ^ 2 = K * (q ^ 2 + S * q + D) ∧
      M ^ 2 - s * L * M + d * L ^ 2 = K * (1 - S * q + D * q ^ 2) := by
  have hK := zeroConstantPairScale_pos hh hs hd
  let K := zeroConstantPairScale h s d
  let S := (directPhysicalPair h s d).1
  let D := (directPhysicalPair h s d).2
  let L := q + h
  let M := 1 - h * q
  have hS : K * S = 2 * h + s * (1 - h ^ 2) - 2 * d * h := by
    unfold K S directPhysicalPair zeroConstantPairScale
    exact mul_div_cancel₀ _ hK.ne'
  have hD : K * D = h ^ 2 + s * h + d := by
    unfold K D directPhysicalPair zeroConstantPairScale
    exact mul_div_cancel₀ _ hK.ne'
  change L ^ 2 + s * L * M + d * M ^ 2 = K * (q ^ 2 + S * q + D) ∧
    M ^ 2 - s * L * M + d * L ^ 2 = K * (1 - S * q + D * q ^ 2)
  unfold L M K zeroConstantPairScale at *
  constructor
  · linear_combination -q * hS - hD
  · linear_combination q * hS - q ^ 2 * hD

/-- The same physical width and common closed endpoint constrain the
two flat coefficients throughout the small branch. -/
theorem zeroConstantPair_flat_bounds {h s d : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hd : 0 ≤ d) (hd₁ : d < 1) (hs : s ≤ 0)
    (hW : 2 * d * (h⁻¹ - h) ≤ s * (d - 1))
    (hprod : ∀ q > h, 0 < (q ^ 2 + s * q + d) * (1 - s * q + d * q ^ 2)) :
    let S := (directPhysicalPair h s d).1
    let D := (directPhysicalPair h s d).2
    0 ≤ S ∧ 0 ≤ D ∧ D ≤ h ^ 2 := by
  let K := zeroConstantPairScale h s d
  have hK : 0 < K := zeroConstantPairScale_pos hh hs hd
  obtain ⟨hdh, hsh⟩ := zeroConstant_small_pair_bounds hh hh₁ hd hd₁ hs hW hprod
  have hh₂ : h ^ 2 < 1 := by
    have h := (sq_lt_sq₀ hh.le (by norm_num : 0 ≤ (1 : ℝ))).mpr hh₁
    simpa only [one_pow] using h
  have hq₀ : 0 ≤ h ^ 2 + s * h + d := by
    have hc : IsClosed {q : ℝ | 0 ≤ q ^ 2 + s * q + d} :=
      isClosed_le continuous_const (by fun_prop)
    have hsub : Ioi h ⊆ {q : ℝ | 0 ≤ q ^ 2 + s * q + d} := by
      intro q hq
      exact (zeroConstant_residual_products_pos hh hd hprod hq).1.le
    have hcl := closure_minimal hsub hc
    rw [closure_Ioi] at hcl
    exact hcl (self_mem_Ici)
  have hs₁ : 0 ≤ 2 * h + s * (1 - h ^ 2) - 2 * d * h := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hdh) hh.le
    have h₂ := mul_nonneg (show 0 ≤ 2 * h + s by linarith only [hsh])
      (sub_nonneg.mpr hh₂.le)
    nlinarith only [h₁, h₂]
  have hdL : d * (1 - h ^ 2) ≤ -s * h := by
    have hhW := mul_le_mul_of_nonneg_right hW hh.le
    rw [show h⁻¹ - h = (1 - h ^ 2) / h by field_simp [hh.ne'] <;> ring] at hhW
    have hr : 2 * d * ((1 - h ^ 2) / h) * h = 2 * d * (1 - h ^ 2) := by
      rw [mul_assoc, div_mul_cancel₀ _ hh.ne']
    rw [hr] at hhW
    have hbound := mul_nonneg (neg_nonneg.mpr hs) (mul_nonneg hd hh.le)
    have hbase := mul_nonneg hd (sub_nonneg.mpr hh₂.le)
    nlinarith only [hhW, hbound, hbase]
  refine ⟨div_nonneg hs₁ hK.le, div_nonneg hq₀ hK.le, ?_⟩
  change (h ^ 2 + s * h + d) / K ≤ h ^ 2
  apply (div_le_iff₀ hK).mpr
  have hgap := mul_nonneg (sub_nonneg.mpr hdL) (add_nonneg zero_le_one (sq_nonneg h))
  unfold K zeroConstantPairScale
  linear_combination hgap

end SPR.N7
