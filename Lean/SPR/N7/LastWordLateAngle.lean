import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# One lower angle fee across the entire physical late interval

The positive residual radius is fixed. The rational angular term
has interval superlevel sets, proved by a quadratic interpolation.
The two endpoint estimates use the actual late distance and the
same lower bound on the preceding pole.
-/

namespace SPR.N7

/-- The flat expression of the late angular increment in the original chart. -/
noncomputable def lastWordFlatAngleIncrement (T h t : ℝ) : ℝ :=
  (T - t) * t / (t ^ 2 + 4 * h)

/-- A strict common nonnegative bound at the two ends remains strict inside. -/
theorem lastWordFlat_angle_of_ends {T h y d t L : ℝ}
    (hh : 0 < h) (hlt : 0 ≤ L) (hyt : y ≤ t) (htd : t ≤ d)
    (hy : L < lastWordFlatAngleIncrement T h y)
    (hd : L < lastWordFlatAngleIncrement T h d) :
    L < lastWordFlatAngleIncrement T h t := by
  rcases eq_or_lt_of_le (hyt.trans htd) with he | hl
  · have ht := le_antisymm htd (he ▸ hyt)
    rwa [ht]
  have hden (v : ℝ) : 0 < v ^ 2 + 4 * h := by positivity
  let q (v : ℝ) := (T - v) * v - L * (v ^ 2 + 4 * h)
  have hy' : 0 < q y := sub_pos.mpr ((lt_div_iff₀ (hden y)).mp hy)
  have hd' : 0 < q d := sub_pos.mpr ((lt_div_iff₀ (hden d)).mp hd)
  have h₀ : 0 < (d - t) * q y + (t - y) * q d := by
    rcases eq_or_lt_of_le hyt with heq | hl'
    · rw [← heq, sub_self, zero_mul, add_zero]
      exact mul_pos (sub_pos.mpr hl) hy'
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr htd) hy'.le)
        (mul_pos (sub_pos.mpr hl') hd')
  have h₁ := mul_nonneg (mul_nonneg (add_nonneg zero_le_one hlt)
    (sub_nonneg.mpr hyt)) (sub_nonneg.mpr htd)
  have he :
      (d - y) * q t = (d - t) * q y + (t - y) * q d +
        (d - y) * ((1 + L) * (t - y) * (d - t)) := by unfold q; ring
  have hq : 0 < q t := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hl.le)
    rw [he]
    exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg (sub_nonneg.mpr hl.le) h₁)
  exact (lt_div_iff₀ (hden t)).mpr (sub_pos.mp hq)

/-- The actual first late gap and the true early angular bound pay the
same strict positive angle over the complete late window. -/
theorem lastWordFlat_angle_lower {T h y d Z t : ℝ}
    (hh : 0 < h) (hZ : 0 < Z) (hdy : Z < d - y) (hTd : Z < T - d)
    (hy : (7 / 12 : ℝ) * √h ≤ y) (hyt : y ≤ t) (htd : t ≤ d) :
    Z * d / (d ^ 2 + 4 * h) < lastWordFlatAngleIncrement T h t := by
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have hs₂ : (√h) ^ 2 = h := Real.sq_sqrt hh.le
  have hy₀ := (mul_pos (by norm_num : (0 : ℝ) < 7 / 12) hs).trans_le hy
  have hyd : y < d := by linarith only [hZ, hdy]
  have hd₀ := hy₀.trans hyd
  have hTd₀ : 0 < T - d := hZ.trans hTd
  have hden (v : ℝ) : 0 < v ^ 2 + 4 * h := by positivity
  let R (v : ℝ) := v / (v ^ 2 + 4 * h)
  have hRd : 0 < R d := div_pos hd₀ (hden d)
  have hRy : 0 < R y := div_pos hy₀ (hden y)
  have hL : 0 ≤ Z * d / (d ^ 2 + 4 * h) := by positivity
  apply lastWordFlat_angle_of_ends hh hL hyt htd
  · have hyFee : Z * R d < (T - y) * R y := by
      by_cases hLarge : 2 * √h ≤ y
      · have hx : 4 * h ≤ y * d := by
          have he := mul_le_mul hLarge (hLarge.trans hyd.le)
            (mul_pos (by norm_num : (0 : ℝ) < 2) hs).le hy₀.le
          nlinarith only [he, hs₂]
        have hR : R d ≤ R y := by
          apply (div_le_div_iff₀ (hden d) (hden y)).mpr
          nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hyd.le)]
        have hZy : Z < T - y := by linarith only [hTd, hyd]
        exact (mul_le_mul_of_nonneg_left hR hZ.le).trans_lt (mul_lt_mul_of_pos_right hZy hRy)
      · have hSmall := le_of_lt (lt_of_not_ge hLarge)
        have hEarly : 1 / (4 * √h) ≤ 2 * R y := by
          unfold R
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ (by positivity) (hden y)).mpr
          have hm := mul_le_mul_of_nonneg_right hy hs.le
          have hb := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hSmall)
          nlinarith only [hm, hb, hs₂, hh]
        have hLate : R d ≤ 1 / (4 * √h) := by
          apply (div_le_div_iff₀ (hden d) (by positivity)).mpr
          nlinarith only [hs₂, sq_nonneg (d - 2 * √h)]
        have hZy : 2 * Z < T - y := by linarith only [hTd, hdy]
        calc
          Z * R d ≤ Z * (2 * R y) := mul_le_mul_of_nonneg_left (hLate.trans hEarly) hZ.le
          _ = (2 * Z) * R y := by ring
          _ < (T - y) * R y := mul_lt_mul_of_pos_right hZy hRy
    unfold R at hyFee
    simpa only [lastWordFlatAngleIncrement, ← mul_div_assoc] using hyFee
  · unfold lastWordFlatAngleIncrement
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hTd hd₀) (hden d)

end SPR.N7
