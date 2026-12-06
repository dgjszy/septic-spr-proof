import SPR.N7.DirectLastHighOriginHead

/-!
# Explicit rational caps for the genuine first early height

The flat map is increasing in the original relative frequency.
The saturated high-origin and half-origin heights are its values
at two exact rational thresholds.
-/

namespace SPR.N7

/-- The flat frequency of an original relative position. -/
noncomputable def directLastRelativeFrequency (A s : ℝ) : ℝ := (A * s - 4) / (A + s)

/-- The explicit inverse first-height cap in the large origin range. -/
noncomputable def directLastHighOriginCap (A : ℝ) : ℝ :=
  15 * A * (13 * A - 4) / (13 * (30 - 11 * A))

/-- The flat map strictly preserves order above the original cutoff. -/
theorem directLast_relativeFrequency_lt {A s t : ℝ}
    (hs : 0 < A + s) (hst : s < t) :
    directLastRelativeFrequency A s < directLastRelativeFrequency A t := by
  unfold directLastRelativeFrequency
  apply (div_lt_div_iff₀ hs (hs.trans (add_lt_add_right hst A))).mpr
  nlinarith only [mul_pos (show 0 < A ^ 2 + 4 by positivity) (sub_pos.mpr hst)]

/-- On the permitted high-origin range the rational cap is strictly increasing. -/
theorem directLast_highOriginCap_lt {A B : ℝ}
    (hA : 1 / 4 ≤ A) (hAB : A < B) (hB : B ≤ 6 / 5) :
    directLastHighOriginCap A < directLastHighOriginCap B := by
  have hC : 0 < 390 * (A + B) - 120 - 143 * A * B := by
    have h₁ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 143 * A by linarith only [hA])
    linarith only [h₁, hA, hAB]
  unfold directLastHighOriginCap
  apply (div_lt_div_iff₀ (by linarith only [hAB, hB]) (by linarith only [hB])).mpr
  nlinarith only [mul_pos (sub_pos.mpr hAB) hC]

/-- The exact high-origin cap appears with a positive physical
denominator and reproduces the virtual maximum first height. -/
theorem directLast_high_origin_height_exact {h : ℝ}
    (hh : 0 < h) (hh₁ : h < 1)
    (hA : directPhysicalEndpoint h ≤ 6 / 5) :
    let A := directPhysicalEndpoint h
    0 < A + directLastHighOriginCap A ∧
      directLastFirstHeight (directCayley h 1) (directCayley h (13 / 2)) h⁻¹ =
        directLastRelativeFrequency A (directLastHighOriginCap A) := by
  let A := directPhysicalEndpoint h
  have hA₀ : 0 < A := sub_pos.mpr (hh₁.trans ((one_lt_inv₀ hh).mpr hh₁))
  have hA₁ : 0 < 13 * (30 - 11 * A) := by linarith only [hA]
  have hsum : A + directLastHighOriginCap A =
      A * (330 + 52 * A) / (13 * (30 - 11 * A)) := by
    unfold directLastHighOriginCap
    have hD : 390 - A * 143 ≠ 0 := by linarith only [hA]
    ring_nf
    field_simp [hD] <;> ring
  have hP : 0 < A + directLastHighOriginCap A := by rw [hsum]; positivity
  refine ⟨hP, ?_⟩
  have hH₁ : 0 < 1 - h := sub_pos.mpr hh₁
  have hH₂ : 0 < 1 + h := by positivity
  have hH₃ : 0 < (13 / 2 : ℝ) - h := by linarith only [hh₁]
  have hH₄ : 0 < 1 + (13 / 2 : ℝ) * h := by positivity
  have hD : 30 - 11 * A ≠ 0 := by linarith only [hA]
  have hE : 330 + 52 * A ≠ 0 := (by positivity : 0 < 330 + 52 * A).ne'
  change directLastFirstHeight (directCayley h 1) (directCayley h (13 / 2)) h⁻¹ =
    directLastRelativeFrequency A (directLastHighOriginCap A)
  unfold directLastRelativeFrequency directLastFirstHeight directCayley
  rw [hsum]
  unfold directLastHighOriginCap
  field_simp [hh.ne', hH₁.ne', hH₂.ne', hH₃.ne', hH₄.ne', hA₀.ne', hD, hE]
  unfold A directPhysicalEndpoint at *
  field_simp [hh.ne']
  ring_nf
  have hD' : -11 + h * 30 + h ^ 2 * 11 ≠ 0 := by
    intro hz
    apply hD
    have he : h * (30 - 11 * (h⁻¹ - h)) = -11 + h * 30 + h ^ 2 * 11 := by
      field_simp [hh.ne'] <;> ring
    exact (mul_eq_zero.mp (he.trans hz)).resolve_left hh.ne'
  have hH₃' : 13 - h * 2 ≠ 0 := by intro hz; exact hH₃.ne' (by linarith only [hz])
  field_simp [hD', hH₃'] <;> ring

/-- The virtual half-origin upper height is strictly below the image
of twice the original first pole throughout the actual first-pole range. -/
theorem directLast_half_origin_height_lt {u : ℝ} (hu : 1 / 2 < u) (hu₁ : u ≤ 1) :
    directLastFirstHeight (directCayley (1 / 2) u)
        (directCayley (1 / 2) (13 / (2 * u))) 2 <
      directLastRelativeFrequency (3 / 2) (2 * u) := by
  let P := 448 * u ^ 4 - 1668 * u ^ 3 - 435 * u ^ 2 + 312 * u + 1352
  let D := 26 * u * (8 * u ^ 2 - 33 * u + 52)
  let T := 2 * u - P / D
  have hu₀ : 0 < u := (by norm_num : (0 : ℝ) < 1 / 2).trans hu
  have hD₀ : 0 < 8 * u ^ 2 - 33 * u + 52 := by nlinarith only [sq_nonneg u, hu₁]
  have hD : 0 < D := by unfold D; positivity
  let a := 1 - u
  have ha : 0 ≤ a := sub_nonneg.mpr hu₁
  have ha₁ : a ≤ 1 / 2 := by unfold a; linarith only [hu]
  have he : P = 9 + 3770 * a - 2751 * a ^ 2 - 124 * a ^ 3 + 448 * a ^ 4 := by unfold P a; ring
  have ha₂ := mul_le_mul_of_nonneg_left ha₁ ha
  have ha₃ := mul_le_mul_of_nonneg_left ha₁ (sq_nonneg a)
  have hP : 0 < P := by nlinarith only [he, ha, ha₂, ha₃, pow_nonneg ha 4]
  have hTsum : (3 / 2 : ℝ) + T = (2 * u - 1) * (-16 * u ^ 3 + 124 * u ^ 2 + 988 * u + 1352) / D := by
    unfold T
    field_simp [hD.ne']
    unfold D P
    ring
  have hG : 0 < -16 * u ^ 3 + 124 * u ^ 2 + 988 * u + 1352 := by
    nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu₁), sq_nonneg u, hu₀]
  have hT : 0 < (3 / 2 : ℝ) + T := by rw [hTsum]; exact div_pos (mul_pos (by linarith only [hu]) hG) hD
  have hT' : T < 2 * u := sub_lt_self _ (div_pos hP hD)
  have hWidth₀ : 0 < u - 1 / 2 := sub_pos.mpr hu
  have hWidth₁ : 0 < 1 + (1 / 2 : ℝ) * u := by positivity
  have hWidth₂ : 0 < 13 / (2 * u) - 1 / 2 := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mpr
    linarith only [hu₁]
  have hWidth₃ : 0 < 1 + (1 / 2 : ℝ) * (13 / (2 * u)) := by positivity
  have hRead : directLastFirstHeight (directCayley (1 / 2) u)
      (directCayley (1 / 2) (13 / (2 * u))) 2 = directLastRelativeFrequency (3 / 2) T := by
    unfold directLastFirstHeight directCayley directLastRelativeFrequency
    rw [hTsum]
    unfold T
    field_simp [hu₀.ne', hWidth₀.ne', hWidth₁.ne', hWidth₂.ne', hWidth₃.ne', hD.ne',
      hG.ne', (show 0 < 2 * u - 1 by linarith only [hu]).ne']
    unfold D P
    ring_nf
    have h₁ : -1 + u * 2 ≠ 0 := by linarith only [hu]
    have h₂ : 13 - u ≠ 0 := by linarith only [hu₁]
    have h₃ : -13 + u * 27 - u ^ 2 * 2 ≠ 0 := by
      have hz := mul_pos (sub_pos.mpr hu) (show 0 < 13 - u by linarith only [hu₁])
      nlinarith only [hz]
    have h₄ : -1352 + u * 1716 + u ^ 2 * 1852 + u ^ 3 * 264 - u ^ 4 * 32 ≠ 0 := by
      have hz := mul_pos (show 0 < 2 * u - 1 by linarith only [hu]) hG
      nlinarith only [hz]
    field_simp [h₁, h₂, h₃, h₄] <;> ring
  rw [hRead]
  exact directLast_relativeFrequency_lt hT hT'

end SPR.N7
