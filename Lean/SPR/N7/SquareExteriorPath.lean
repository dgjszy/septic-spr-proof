import SPR.N7.SquareExteriorAmplitude

/-!
# Continuous exterior motion with the early amplitude as parameter

The two end amplitudes bracket every required contact sum.
Inverting that sum gives a continuous inverse exterior
coordinate and keeps the original quadratic width zero.
-/

namespace SPR.N7

open Set

namespace SquareExteriorPrices

variable (A : SquareExteriorPrices)

/-- The normalized contact sum prescribed by zero quadratic width. -/
noncomputable def amplitudeSum (x : ℝ) : ℝ := (1 + A.t + A.i₁ x / A.i₂ x) / 2

/-- The inverse exterior at the amplitude, using the exact inversion. -/
noncomputable def exteriorAt (x : ℝ) : ℝ :=
  (A.k₁ + A.amplitudeSum x * A.k₂) / (A.gap₁ + A.amplitudeSum x * A.gap₂)

/-- Both coordinates of the motion are the same in either direction. -/
theorem amplitudeSum_eq {r x : ℝ} (hx : 0 < A.i₂ x) (h : A.quadraticBudget r x = 0) :
    A.amplitudeSum x = A.rootSum r := by
  have hi : A.i₁ x = (2 * A.rootSum r - 1 - A.t) * A.i₂ x := sub_eq_zero.mp h
  unfold amplitudeSum
  rw [hi, mul_div_cancel_right₀ _ hx.ne']
  ring

/-- With fixed zero quadratic budget, the early linear coefficient
is positive throughout the physical inverse interval. -/
theorem quadraticBudget_linear_pos {r x : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : 0 < A.i₂ x) (h : A.quadraticBudget r x = 0) : 0 < A.i₁ x := by
  rw [show A.i₁ x = (2 * A.rootSum r - 1 - A.t) * A.i₂ x from sub_eq_zero.mp h]
  exact mul_pos (by linarith only [A.rootSum_gt_one hr.1 hr.2, A.t_lt_one]) hx

/-- The zero quadratic budget fixes the strict upper bound on the
original amplitude. -/
theorem quadraticBudget_amplitude_bound {r x : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : x ≤ 1) (h₂ : 0 < A.i₂ x) (h : A.quadraticBudget r x = 0) :
    x < 1 - A.Q := by
  have h₁ := A.quadraticBudget_linear_pos hr h₂ h
  have he : A.i₂ x * (A.t * (1 - A.t)) =
      A.t + (1 - A.t) * A.earlyZero x - A.earlyFirst x :=
    div_mul_cancel₀ _ (mul_pos A.t_pos (sub_pos.mpr A.t_lt_one)).ne'
  have hi₁ : A.earlyFirst x =
      A.earlyZero x + A.i₁ x * A.t + A.i₂ x * A.t ^ 2 := by
    unfold i₁
    linear_combination he
  have hS : 0 ≤ A.earlyZero x := by unfold earlyZero; positivity
  have hmain : A.earlyFirst x > A.t ^ 2 := by
    rw [hi₁, show A.i₂ x = 1 - A.earlyZero x - A.i₁ x by unfold i₁; ring]
    have h₀ := mul_nonneg hS (show 0 ≤ 1 - A.t ^ 2 by
      nlinarith only [mul_pos A.t_pos (sub_pos.mpr A.t_lt_one), A.t_lt_one])
    have hgain := mul_pos h₁ (mul_pos A.t_pos (sub_pos.mpr A.t_lt_one))
    nlinarith only [h₀, hgain]
  have heq : A.earlyFirst x = (A.t * ((1 - x) / A.Q)) ^ 2 := by
    unfold earlyFirst
    rw [mul_pow, div_pow, mul_div_assoc]
  rw [heq] at hmain
  have hr' := (sq_lt_sq₀ A.t_pos.le
    (mul_nonneg A.t_pos.le (div_nonneg (sub_nonneg.mpr hx) A.Q_pos.le))).mp hmain
  have hquot := (one_lt_div A.Q_pos).mp
    (lt_of_mul_lt_mul_left (by simpa only [mul_one] using hr') A.t_pos.le)
  linarith only [hquot]

/-- The amplitude root strictly advances from the finite initial chart
to its valid value at inverse exterior zero. -/
theorem quadraticBudget_at_zero_exists {r₀ x₀ : ℝ} (hr : r₀ ∈ Ioc (0 : ℝ) 1)
    (hx : x₀ ∈ Ioo (0 : ℝ) 1) (h₂ : 0 < A.i₂ x₀)
    (h : A.quadraticBudget r₀ x₀ = 0) :
    ∃ x₁ ∈ Ioo x₀ 1, A.quadraticBudget 0 x₁ = 0 := by
  obtain ⟨x₁, hx₁, hz⟩ :=
    A.quadraticBudget_root_exists ⟨hr.1.le, hr.2⟩ ⟨le_rfl, hr.1.le⟩ hx h₂ h
  refine ⟨x₁, ⟨hx₁.1.lt_of_ne ?_, hx₁.2⟩, hz⟩
  intro he
  have hs : A.rootSum 0 < A.rootSum r₀ := A.rootSum_strictMonoOn (by norm_num) hr.2 hr.1
  rw [← he] at hz
  unfold quadraticBudget at h hz
  nlinarith only [h, hz, mul_pos (sub_pos.mpr hs) h₂]

/-- On the amplitude interval the first high coefficient decreases,
the second increases, and the prescribed contact sum is strictly decreasing. -/
theorem amplitudeSum_strictAntiOn {x₀ x₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (h₂ : 0 < A.i₂ x₀) (h₁ : 0 < A.i₁ x₁) :
    StrictAntiOn A.amplitudeSum (Icc x₀ x₁) := by
  have hi₂ (x : ℝ) (hx : x ∈ Icc x₀ x₁) : 0 < A.i₂ x := by
    rcases hx.1.eq_or_lt with hf | hf
    · rwa [← hf]
    exact h₂.trans (A.early_coeffs_order hx₀ hf (hx.2.trans hx₁)).2
  have hi₁ (x : ℝ) (hx : x ∈ Icc x₀ x₁) : 0 < A.i₁ x := by
    rcases hx.2.eq_or_lt with hf | hf
    · rwa [hf]
    exact h₁.trans (A.early_coeffs_order (hx₀.trans hx.1) hf hx₁).1
  intro x hx y hy hxy
  obtain ⟨hdec, hinc⟩ := A.early_coeffs_order (hx₀.trans hx.1) hxy (hy.2.trans hx₁)
  have hratio := (div_lt_div_of_pos_right hdec (hi₂ y hy)).trans_le
    (div_le_div_of_nonneg_left (hi₁ x hx).le (hi₂ x hx) hinc.le)
  unfold amplitudeSum
  linarith only [hratio]

/-- The rational inverse exterior path has a genuine zero quadratic
budget at every point and a positive denominator. -/
theorem exteriorAt_spec {r₀ x₀ x₁ x : ℝ} (hr : r₀ ∈ Ioc (0 : ℝ) 1)
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ 1) (h₂ : 0 < A.i₂ x₀)
    (h₀ : A.quadraticBudget r₀ x₀ = 0) (h₁ : A.quadraticBudget 0 x₁ = 0)
    (hx : x ∈ Icc x₀ x₁) :
    let r := A.exteriorAt x
    r ∈ Icc 0 r₀ ∧ A.quadraticBudget r x = 0 ∧ 0 < A.i₂ x ∧
      0 < A.gap₁ + A.amplitudeSum x * A.gap₂ := by
  have he₂ (u : ℝ) (hu : u ∈ Icc x₀ x₁) : 0 < A.i₂ u := by
    rcases hu.1.eq_or_lt with h | h
    · rwa [← h]
    exact h₂.trans (A.early_coeffs_order hx₀ h (hu.2.trans hx₁)).2
  have hi₂ := he₂ x hx
  have h10 : x₀ ≤ x₁ := hx.1.trans hx.2
  have hi₂' := he₂ x₁ ⟨h10, le_rfl⟩
  have hi₁' := A.quadraticBudget_linear_pos (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hi₂' h₁
  have hmono := A.amplitudeSum_strictAntiOn hx₀ hx₁ h₂ hi₁'
  have hsum₀ := A.amplitudeSum_eq h₂ h₀
  have hsum₁ := A.amplitudeSum_eq hi₂' h₁
  have hs : A.amplitudeSum x ∈ Icc (A.rootSum 0) (A.rootSum r₀) := by
    rw [← hsum₀, ← hsum₁]
    exact ⟨hmono.antitoneOn hx ⟨h10, le_rfl⟩ hx.2,
      hmono.antitoneOn ⟨le_rfl, h10⟩ hx hx.1⟩
  have hcont : ContinuousOn A.rootSum (Icc 0 r₀) := by
    apply ContinuousOn.div
    · unfold g₁
      fun_prop
    · unfold g₂
      fun_prop
    · intro u hu
      exact (A.g₂_pos (hu.2.trans hr.2)).ne'
  obtain ⟨r, hr', hsum⟩ := intermediate_value_Icc hr.1.le hcont hs
  obtain ⟨hden, hinv⟩ := A.inverse_exterior_from_sum (hr'.2.trans hr.2)
  rw [hsum] at hden hinv
  change r = A.exteriorAt x at hinv
  have hz : A.quadraticBudget r x = 0 := by
    have hproduct := div_mul_cancel₀ (A.i₁ x) hi₂.ne'
    unfold quadraticBudget
    rw [hsum]
    unfold amplitudeSum
    linear_combination -hproduct
  rw [← hinv]
  exact ⟨hr', hz, hi₂, hden⟩

end SquareExteriorPrices

end SPR.N7
