import SPR.N7.SinglePoleFixedConjugate

/-!
# The original contacts in the fixed-conjugate polynomial family

The contact-ratio order gives the open conjugate window. It
also puts the actual contact ratio strictly inside the interval
where the first moving contact can reach the first reference pole.
-/

namespace SPR.N7

/-- The reference-pole ratios determine the closed contact motion
and agree with the original quadratic at the starting point. -/
theorem singlePole_conjugate_fiber {u l m v : ℝ}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hK₀ : singlePoleContactRatio l m v < singlePoleContactRatio l m 0)
    (hK₁ : singlePoleContactRatio l m u < singlePoleContactRatio l m v) :
    let τ := singlePoleConjugate l m v
    let q := singlePoleContactRatio l m v
    let q₀ := (v - u) * (u - τ) / (1 - u)
    0 < τ ∧ τ < u ∧ q₀ < q ∧
      ∀ t, singlePoleContactFamily τ v q t = (t - l) * (t - m) := by
  let τ := singlePoleConjugate l m v
  let q := singlePoleContactRatio l m v
  let K := singlePoleContactRatio l m
  let q₀ := (v - u) * (u - τ) / (1 - u)
  have huv := hul.trans (hlm.trans hmv)
  have hv₀ := hu.trans huv
  have hβ := sub_pos.mpr (huv.trans hv)
  have hd := sub_pos.mpr hv
  have hdiff₀ : K 0 - q = v * τ := by
    simpa only [sub_zero, div_one] using singlePole_contact_ratio_difference
      (l := l) (m := m) hv.ne (zero_ne_one : (0 : ℝ) ≠ 1)
  have hdiff₁ : K u - q = (v - u) * (τ - u) / (1 - u) :=
    singlePole_contact_ratio_difference hv.ne (huv.trans hv).ne
  have hτ₀ : 0 < τ := by
    have he := sub_pos.mpr hK₀
    change 0 < K 0 - q at he
    rw [hdiff₀] at he
    exact pos_of_mul_pos_right he hv₀.le
  have hτ : τ < u := by
    have he := sub_neg.mpr hK₁
    change K u - q < 0 at he
    rw [hdiff₁] at he
    have he' := (div_lt_iff₀ hβ).mp he
    rw [zero_mul] at he'
    exact sub_neg.mp (neg_of_mul_neg_right he' (sub_nonneg.mpr huv.le))
  have hq : q₀ < q := by
    have huK : 0 < K u := div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hul)
      (sub_neg.mpr (hul.trans hlm))) hβ
    have he : K u = q - q₀ := by
      unfold q₀
      have hsum : (v - u) * (u - τ) / (1 - u) = -(K u - q) := by
        rw [hdiff₁, ← neg_div, ← mul_neg, neg_sub]
      linarith only [hsum]
    rw [he] at huK
    exact sub_pos.mp huK
  refine ⟨hτ₀, hτ, hq, ?_⟩
  intro t
  change singlePoleContactFamily τ v q t = _
  unfold singlePoleContactFamily τ q singlePoleConjugate singlePoleContactRatio
  field_simp [hd.ne']
  ring

end SPR.N7
