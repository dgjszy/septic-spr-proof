import SPR.N7.DirectFiveHeadLevel
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The stationary last root cannot be a left endpoint

At a fixed shift the gain is quadratic in the last root. A positive
stationary value above the negative collision value has negative
curvature. That curvature also gives the derivative of the partial
along a fixed-head path at the stationary point.
-/

namespace SPR.N7.DirectFiveJets

open Polynomial

variable (J : DirectFiveJets)

local notation "gainReadout" => (-(lcoeff ℝ 3))

/-- The coefficient of the quadratic gain as the last root moves with
the shift held fixed. -/
noncomputable def quadraticGain (β : ℝ) : ℝ :=
  gainReadout (directHermite J.a J.b ((J.a + β) * J.ja) ((J.b + β) * J.jb)
    ((J.a + β) * J.da + J.ja) ((J.b + β) * J.db + J.jb))

/-- The exact expansion about any fixed last-root parameter. -/
theorem gain_offset (w β r : ℝ) :
    J.gain (w + r) β = J.gain w β + r * J.lastGain w β + r ^ 2 * J.quadraticGain β := by
  change gainReadout (J.curve (w + r) β) = gainReadout (J.curve w β) +
    r * gainReadout (J.lastPartial w β) + r ^ 2 * J.quadraticGain β
  unfold quadraticGain curve lastPartial
  rw [← directHermite_image_add_smul, ← directHermite_image_add_smul]
  congr 2 <;> ring

/-- At a stationary positive value, a negative collision value requires
strictly negative quadratic coefficient. -/
theorem quadraticGain_neg_of_stationary {w β : ℝ}
    (hc : J.gain J.b β < 0) (hg : 0 < J.gain w β)
    (hlast : J.lastGain w β = 0) : J.quadraticGain β < 0 := by
  have h := J.gain_offset w β (J.b - w)
  rw [show w + (J.b - w) = J.b by ring, hlast, mul_zero, add_zero] at h
  have hneg : (J.b - w) ^ 2 * J.quadraticGain β < 0 := by linarith only [h, hc, hg]
  by_contra! hnonneg
  exact (mul_nonneg (sq_nonneg _) hnonneg).not_gt hneg

/-- Along any path whose shift is stationary at the point, the derivative
of the last-root partial is twice the fixed-shift quadratic coefficient. -/
theorem hasDerivAt_lastGain_of_stationary_shift {β : ℝ → ℝ} {w : ℝ}
    (hβ : HasDerivAt β 0 w) :
    HasDerivAt (fun s ↦ J.lastGain s (β s)) (2 * J.quadraticGain (β w)) w := by
  have value (x j : ℝ) :
      HasDerivAt (fun s ↦ 2 * (s - x) * ((x + β s) * j)) (2 * ((x + β w) * j)) w := by
    convert (((hasDerivAt_id w).sub_const x).const_mul 2).mul ((hβ.const_add x).mul_const j)
      using 1 <;> simp
  have slope (x j dj : ℝ) :
      HasDerivAt (fun s ↦ 2 * (s - x) * ((x + β s) * dj + j) - 2 * ((x + β s) * j))
        (2 * ((x + β w) * dj + j)) w := by
    have h₁ := (((hasDerivAt_id w).sub_const x).const_mul 2).mul
      (((hβ.const_add x).mul_const dj).add_const j)
    have h₂ := ((hβ.const_add x).mul_const j).const_mul 2
    convert h₁.sub h₂ using 1 <;> simp
  have he := hasDerivAt_directHermite_image gainReadout J.a J.b
    (value J.a J.ja) (value J.b J.jb) (slope J.a J.ja J.da) (slope J.b J.jb J.db)
  convert he using 1
  change 2 * J.quadraticGain (β w) =
    gainReadout (directHermite J.a J.b _ _ _ _)
  have hzero := directHermite_image_add_smul gainReadout J.a J.b 2 0 0 0 0
    ((J.a + β w) * J.ja) ((J.b + β w) * J.jb)
    ((J.a + β w) * J.da + J.ja) ((J.b + β w) * J.db + J.jb)
  have h₀ := directHermite_image_add_smul gainReadout J.a J.b 1 0 0 0 0 0 0 0 0
  simp only [mul_zero, add_zero, one_mul] at h₀
  have hn : gainReadout (directHermite J.a J.b 0 0 0 0) = 0 := by linarith only [h₀]
  simpa only [zero_add, quadraticGain, hn] using hzero.symm

/-- If the last-root partial is positive immediately to the right, a
positive gain at a regular head-level limit cannot have zero partial. -/
theorem lastGain_ne_zero_of_right (hab : J.a ≠ J.b) {f p w : ℝ}
    (hn : J.headCoefficient f p w ≠ 0) (hwf : w ≠ f)
    (hfβ : f + J.headShift f p w ≠ 0) (hfA : J.doubleContact.eval f ≠ 0)
    (hshift : J.shiftGain w ≠ 0) (hg : 0 < J.gain w (J.headShift f p w))
    (hc : J.gain J.b (J.headShift f p w) < 0)
    (hpos : ∀ᶠ s in nhdsWithin w (Set.Ioi w), 0 < J.lastGain s (J.headShift f p s)) :
    J.lastGain w (J.headShift f p w) ≠ 0 := by
  intro he
  have hq := J.quadraticGain_neg_of_stationary hc hg he
  have hβ := J.hasDerivAt_headShift hab hn hwf hfβ hfA hshift
  rw [he, mul_zero, zero_div] at hβ
  have hd := J.hasDerivAt_lastGain_of_stationary_shift hβ
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hlt := hlim.eventually (Iio_mem_nhds (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) hq))
  obtain ⟨s, ⟨hpos', hs⟩, hsl⟩ := ((hpos.and self_mem_nhdsWithin).and hlt).exists
  change w < s at hs
  change slope (fun r ↦ J.lastGain r (J.headShift f p r)) w s < 0 at hsl
  rw [slope_def_field, he, sub_zero] at hsl
  exact (div_pos hpos' (sub_pos.mpr hs)).not_gt hsl

end SPR.N7.DirectFiveJets
