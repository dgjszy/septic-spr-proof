import SPR.N7.LastWordZeroConstantFlatPair
import SPR.N7.DirectFlatContactZeros

/-!
# The exact early modulus comparison on the zero constant face

The two transformed coefficients are controlled by the original
width. Comparing directly at the endpoint of their coefficient
region covers both real and conjugate residual factors.
-/

namespace SPR.N7

/-- The original nonnegative constant of the residual pair is the
same flat quadratic evaluated at the negative endpoint. -/
theorem zeroConstantPair_negative_endpoint_nonneg {h s d : ℝ}
    (hh : 0 < h) (hs : s ≤ 0) (hd : 0 ≤ d) :
    let S := (directPhysicalPair h s d).1
    let D := (directPhysicalPair h s d).2
    0 ≤ h ^ 2 - h * S + D := by
  let K := zeroConstantPairScale h s d
  let S := (directPhysicalPair h s d).1
  let D := (directPhysicalPair h s d).2
  have hK := zeroConstantPairScale_pos hh hs hd
  have hh' := (zeroConstantPair_homogeneous hh hs hd (-h)).1
  change (-h + h) ^ 2 + s * (-h + h) * (1 - h * -h) + d * (1 - h * -h) ^ 2 =
    K * ((-h) ^ 2 + S * -h + D) at hh'
  have he : K * (h ^ 2 - h * S + D) = d * (1 + h ^ 2) ^ 2 := by
    linear_combination -hh'
  apply nonneg_of_mul_nonneg_right _ hK
  rw [he]
  positivity

/-- This coefficient comparison avoids choosing roots of the residual
quadratic. It includes repeated factors and zero coefficients. -/
theorem zeroConstantPair_early_envelope {q h S D : ℝ}
    (hh : 0 < h) (hq : 0 < q) (hqT : h * q < 1)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hDh : D ≤ h ^ 2)
    (hEnd : 0 ≤ h ^ 2 - h * S + D) :
    0 < 1 - S * q + D * q ^ 2 ∧
      (q ^ 2 + S * q + D) / (1 - S * q + D * q ^ 2) ≤ ((q + h) / (1 - h * q)) ^ 2 := by
  let A := (q + h) ^ 2
  let B := (1 - h * q) ^ 2
  have hShake : S ≤ 2 * h := by
    by_contra! hn
    nlinarith only [hDh, hEnd, mul_pos hh (sub_pos.mpr hn)]
  have hB := sub_pos.mpr hqT
  have hV : 0 < 1 - S * q + D * q ^ 2 := by
    have hE : 0 ≤ D - h * (S - h) := by linarith only [hEnd]
    have he : (S - h) * q ≤ h * q := mul_le_mul_of_nonneg_right (by linarith only [hShake]) hq.le
    have hp := mul_pos hB (sub_pos.mpr (he.trans_lt hqT))
    nlinarith only [hp, mul_nonneg hE (sq_nonneg q)]
  refine ⟨hV, ?_⟩
  rw [div_pow]
  apply (div_le_div_iff₀ hV (sq_pos_of_pos hB)).mpr
  change (q ^ 2 + S * q + D) * B ≤ A * (1 - S * q + D * q ^ 2)
  have he : A * (1 - S * q + D * q ^ 2) - (q ^ 2 + S * q + D) * B =
      (2 * h - S) * q * (A + B) - (h ^ 2 - D) * (q ^ 2 * A - B) := by
    unfold A B
    ring
  have hp : 0 ≤ q * (A + B) - h * (q ^ 2 * A - B) := by
    have hA₀ := mul_nonneg (mul_nonneg hq.le hB.le) (sq_nonneg (q + h))
    have h' := mul_nonneg (add_nonneg hq.le hh.le) (sq_nonneg (1 - h * q))
    unfold A B
    nlinarith only [hA₀, h']
  by_cases hP : 0 ≤ q ^ 2 * A - B
  · have hE : h ^ 2 - D ≤ h * (2 * h - S) := by linarith only [hEnd]
    have hp₁ := mul_le_mul_of_nonneg_right hE hP
    have hp₂ := mul_nonneg (sub_nonneg.mpr hShake) hp
    nlinarith only [he, hp₁, hp₂]
  · have hp₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hDh) (le_of_not_ge hP)
    have hp₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hShake) hq.le)
      (add_nonneg (sq_nonneg (q + h)) (sq_nonneg (1 - h * q)))
    exact sub_nonneg.mp (he.trans_ge (sub_nonneg.mpr (hp₁.trans hp₂)))

/-- With the real late reference factor, the residual envelope is
strictly below the inverse square of that same factor. -/
theorem zeroConstantPair_early_bound {q w h S D : ℝ}
    (hq : 0 < q) (hqw : q < w) (hh : 0 < h) (hw : h * w < 1)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hDh : D ≤ h ^ 2)
    (hEnd : 0 ≤ h ^ 2 - h * S + D) :
    0 < 1 - S * q + D * q ^ 2 ∧
      (q ^ 2 + S * q + D) / (1 - S * q + D * q ^ 2) *
        ((w - q) / (1 + w * q)) ^ 2 < 1 := by
  have hw₀ := hq.trans hqw
  have hqT := (mul_lt_mul_of_pos_left hqw hh).trans hw
  obtain ⟨hV, hR⟩ := zeroConstantPair_early_envelope hh hq hqT hS hD hDh hEnd
  have hB := sub_pos.mpr hqT
  have hC : 0 < (w - q) / (1 + w * q) := div_pos (sub_pos.mpr hqw) (by positivity)
  have he : (q + h) / (1 - h * q) * ((w - q) / (1 + w * q)) < 1 := by
    rw [div_mul_div_comm]
    apply (div_lt_one (mul_pos hB (by positivity))).mpr
    have h := mul_pos (sub_pos.mpr hw) (show 0 < 1 + q ^ 2 by positivity)
    nlinarith only [h]
  refine ⟨hV, ?_⟩
  have h' := (sq_lt_sq₀ (mul_nonneg (div_nonneg (add_nonneg hq.le hh.le) hB.le) hC.le)
    zero_le_one).mpr he
  rw [mul_pow, one_pow] at h'
  exact (mul_le_mul_of_nonneg_right hR (sq_nonneg _)).trans_lt h'

end SPR.N7
