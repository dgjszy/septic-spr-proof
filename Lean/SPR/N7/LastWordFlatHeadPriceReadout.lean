import SPR.N7.LastWordFlatHeights

/-!
# Explicit frequency transport for the two actual head prices

The same positive reciprocal transformation fixes the square-root
ratio at both early poles and the last reference pole. Its inverse
puts every positive actual frequency in the complete flat interval.
-/

namespace SPR.N7

open Set

/-- The flat frequency of the same positive physical reading. -/
noncomputable def lastWordFlatFrequency (T a : ℝ) : ℝ := T - (T ^ 2 + 4) / a

/-- The positive physical frequency maps strictly below the cutoff. -/
theorem lastWordFlatFrequency_lt {T a : ℝ} (ha : 0 < a) :
    lastWordFlatFrequency T a < T := by
  unfold lastWordFlatFrequency
  exact sub_lt_self _ (div_pos (by positivity) ha)

/-- The exact same physical frequency is recovered by the inverse. -/
theorem lastWordPhysicalFrequency_flat {T a : ℝ} (ha : 0 < a) :
    lastWordPhysicalFrequency T (lastWordFlatFrequency T a) = a := by
  unfold lastWordPhysicalFrequency lastWordFlatFrequency
  have hA : 0 < T ^ 2 + 4 := by positivity
  rw [sub_sub_cancel, div_div_eq_mul_div, mul_div_cancel_left₀ _ hA.ne']

/-- This one map preserves all strict order on the original positive half-line. -/
theorem lastWordFlatFrequency_strictMonoOn (T : ℝ) :
    StrictMonoOn (lastWordFlatFrequency T) (Ioi 0) := by
  intro a ha b hb hab
  unfold lastWordFlatFrequency
  have hA : 0 < T ^ 2 + 4 := by positivity
  exact sub_lt_sub_left (div_lt_div_of_pos_left hA ha hab) _

/-- With the common residual amplitude, the two actual positive head
prices give the same two positive prices at the flat pole positions. -/
theorem lastWordFlat_head_prices {T x y z s f : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hs₀ : 0 < s) (hf₀ : 0 < f)
    (hs : 0 < lastWordDD x y z (fun t ↦ (t - s) * (√((t - T) ^ 2 + 4) / t)))
    (hf : 0 < lastWordDD x y z (fun t ↦ (f - t) * (√((t - T) ^ 2 + 4) / t))) :
    let v := lastWordFlatFrequency T
    0 < lastWordDD (v x) (v y) (v z) (fun t ↦ (t - v s) * lastWordFlatAmplitude t) ∧
    0 < lastWordDD (v x) (v y) (v z) (fun t ↦ (v f - t) * lastWordFlatAmplitude t) := by
  let v := lastWordFlatFrequency T
  let F (t : ℝ) := √((t - T) ^ 2 + 4) / t
  let μ := 1 / lastWordFlatAmplitude T
  have hμ : 0 < μ := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hxy' := (lastWordFlatFrequency_strictMonoOn T) hx hy hxy
  have hyz' := (lastWordFlatFrequency_strictMonoOn T) hy hz hyz
  have hb (a : ℝ) (ha : 0 < a) :
      F (lastWordPhysicalFrequency T (v a)) = μ * lastWordFlatAmplitude (v a) := by
    unfold F μ
    rw [lastWordFlat_amplitude_ratio (lastWordFlatFrequency_lt ha)]
    ring
  have hs' := lastWord_flat_price_positive (a := v s) (ε := 1) hxy' hyz'
    (lastWordFlatFrequency_lt hz) (lastWordFlatFrequency_lt hs₀) hμ
    (hb x hx) (hb y hy) (hb z hz)
    (by simpa only [lastWordPhysicalFrequency_flat hx, lastWordPhysicalFrequency_flat hy,
      lastWordPhysicalFrequency_flat hz, lastWordPhysicalFrequency_flat hs₀, one_mul, F, v] using hs)
  have hf' := lastWord_flat_price_positive (a := v f) (ε := -1) hxy' hyz'
    (lastWordFlatFrequency_lt hz) (lastWordFlatFrequency_lt hf₀) hμ
    (hb x hx) (hb y hy) (hb z hz)
    (by simpa only [lastWordPhysicalFrequency_flat hx, lastWordPhysicalFrequency_flat hy,
      lastWordPhysicalFrequency_flat hz, lastWordPhysicalFrequency_flat hf₀, neg_one_mul,
      neg_sub, F, v] using hf)
  simpa only [one_mul, neg_one_mul, neg_sub] using And.intro hs' hf'

end SPR.N7
