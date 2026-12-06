import SPR.N7.DirectPhysicalOriginMap
import SPR.N7.LastWordFlatPhysicalHeights

/-!
# The first two ordinary reference parameters bound the middle window

The actual early quadratic places the middle parameter on the
positive discriminant branch. The physical Cayley change and the
first height then give a uniform lower bound for the middle pole.
-/

namespace SPR.N7

/-- A genuine early root forces a positive discriminant and selects
the upper branch of the middle reference parameter. -/
theorem directLast_early_discriminant {u v s : ℝ}
    (hu : 0 < u) (hv : u < v)
    (hs : s ^ 2 - (u + v) * s + 2 * (1 + u * v) < 0) :
    0 < u ^ 2 - 6 * u * v + v ^ 2 - 8 ∧ 3 * u < v := by
  have hdisc : 0 < u ^ 2 - 6 * u * v + v ^ 2 - 8 := by
    nlinarith only [hs, sq_nonneg (2 * s - (u + v))]
  refine ⟨hdisc, ?_⟩
  by_contra! h
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv.le)
  nlinarith only [hdisc, h₁, sq_nonneg u, mul_nonneg hu.le (sub_nonneg.mpr hv.le)]

/-- The exact discriminant numerator is strictly negative on the
entire closed small-origin comparison interval. -/
theorem directLast_small_middle_discriminant {h : ℝ}
    (hh : 0 ≤ h) (hh₁ : h ≤ 4 / 9) :
    81 * h ^ 6 - 288 * h ^ 5 - 230 * h ^ 4 + 1152 * h ^ 3 -
      1727 * h ^ 2 + 1440 * h - 392 < 0 := by
  let t := 9 * h / 4
  have ht : 0 ≤ t := by positivity
  have ht₁ : 0 ≤ 1 - t := by unfold t; linarith only [hh₁]
  have he :
      -(81 * h ^ 6 - 288 * h ^ 5 - 230 * h ^ 4 + 1152 * h ^ 3 -
        1727 * h ^ 2 + 1440 * h - 392) =
      392 * (1 - t) ^ 6 + 1712 * t * (1 - t) ^ 5 +
        (244712 / 81) * t ^ 2 * (1 - t) ^ 4 +
        (72992 / 27) * t ^ 3 * (1 - t) ^ 3 +
        (8085656 / 6561) * t ^ 4 * (1 - t) ^ 2 +
        (516304 / 2187) * t ^ 5 * (1 - t) + (3896 / 729) * t ^ 6 := by
    unfold t
    ring
  have hpos : 0 < 392 * (1 - t) ^ 6 + 1712 * t * (1 - t) ^ 5 +
        (244712 / 81) * t ^ 2 * (1 - t) ^ 4 +
        (72992 / 27) * t ^ 3 * (1 - t) ^ 3 +
        (8085656 / 6561) * t ^ 4 * (1 - t) ^ 2 +
        (516304 / 2187) * t ^ 5 * (1 - t) + (3896 / 729) * t ^ 6 := by
    have h₀ : 0 ≤ 392 * (1 - t) ^ 6 := by positivity
    have h₇ : 0 ≤ (3896 / 729 : ℝ) * t ^ 6 := by positivity
    have hmid : 0 ≤ 1712 * t * (1 - t) ^ 5 + (244712 / 81) * t ^ 2 * (1 - t) ^ 4 +
        (72992 / 27) * t ^ 3 * (1 - t) ^ 3 + (8085656 / 6561) * t ^ 4 * (1 - t) ^ 2 +
        (516304 / 2187) * t ^ 5 * (1 - t) := by positivity
    rcases eq_or_lt_of_le ht with heq | hne
    · have hp : 0 < 392 * (1 - t) ^ 6 := by rw [← heq]; norm_num
      linarith only [hp, hmid, h₇]
    · have hp : 0 < (3896 / 729 : ℝ) * t ^ 6 := by positivity
      linarith only [h₀, hmid, hp]
  linarith only [he, hpos]

/-- For an origin parameter up to four ninths, the true early root
already places the middle pole beyond both required thresholds. -/
theorem directLast_small_middle_window {h u v s : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 4 / 9) (hhu : h < u) (huv : u < v)
    (hs : s ^ 2 - (u + v) * s + 2 * (1 + u * v) < 0) :
    let V := directCayley h v
    4 / 3 < V ∧ 16 / 9 < h + V := by
  let V := directCayley h v
  have hu := hh.trans hhu
  have hv := hu.trans huv
  obtain ⟨hD, h₃⟩ := directLast_early_discriminant hu huv hs
  suffices hV : 16 / 9 < h + V from ⟨by linarith only [hV, hh₁], hV⟩
  by_contra! hV
  let Y := 9 - 16 * h + 9 * h ^ 2
  have hY : 0 < Y := by unfold Y; nlinarith only [hh₁, sq_nonneg h]
  have hV' : v * Y ≤ 16 := by
    unfold V directCayley at hV
    have h₁ : (v - h) / (1 + h * v) ≤ 16 / 9 - h := by linarith only [hV]
    have h₂ := (div_le_iff₀ (show 0 < 1 + h * v by positivity)).mp h₁
    unfold Y
    linarith only [h₂]
  let b := (16 : ℝ) / Y
  have hb : v ≤ b := (le_div_iff₀ hY).mpr hV'
  have hDisc : 0 < h ^ 2 - 6 * h * b + b ^ 2 - 8 := by
    have h₁ := mul_pos (sub_pos.mpr hhu) (show 0 < 6 * v - h - u by linarith only [h₃, hu, hhu])
    have h₂ := mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ b + v - 6 * h by linarith only [hb, h₃, hhu])
    nlinarith only [hD, h₁, h₂]
  have hClear : (h ^ 2 - 6 * h * b + b ^ 2 - 8) * Y ^ 2 =
      81 * h ^ 6 - 288 * h ^ 5 - 230 * h ^ 4 + 1152 * h ^ 3 -
      1727 * h ^ 2 + 1440 * h - 392 := by
    unfold b
    field_simp [hY.ne']
    unfold Y
    ring
  exact (directLast_small_middle_discriminant hh.le hh₁).not_ge
    (hClear ▸ mul_nonneg hDisc.le (sq_nonneg _))

end SPR.N7
