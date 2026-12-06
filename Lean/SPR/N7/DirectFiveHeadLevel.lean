import SPR.N7.DirectFiveHeadFlow

/-!
# The explicit fixed-head branch

The equation at the given head coordinate is affine in the negative-root
parameter. Its coefficient remains nonzero even at shift zero as long as
the three reference root windows and the physical head gap persist.
-/

namespace SPR.N7.DirectFiveJets

open Polynomial

variable (J : DirectFiveJets)

/-- The affine dependence of every readout on the negative-root parameter. -/
theorem readout_shift_affine (L : ℝ[X] →ₗ[ℝ] ℝ) (w β : ℝ) :
    L (J.curve w β) = L (J.curve w 0) + β * L (J.shiftPartial w) := by
  rw [J.curve_eq_shift_jets w β, J.curve_eq_shift_jets w 0]
  unfold shiftPartial
  convert (directHermite_image_add_smul L J.a J.b β
    ((J.a + 0) * ((w - J.a) ^ 2 * J.ja))
    ((J.b + 0) * ((w - J.b) ^ 2 * J.jb))
    ((J.a + 0) * ((w - J.a) ^ 2 * J.da - 2 * (w - J.a) * J.ja) +
      (w - J.a) ^ 2 * J.ja)
    ((J.b + 0) * ((w - J.b) ^ 2 * J.db - 2 * (w - J.b) * J.jb) +
      (w - J.b) ^ 2 * J.jb)
    ((w - J.a) ^ 2 * J.ja) ((w - J.b) ^ 2 * J.jb)
    ((w - J.a) ^ 2 * J.da - 2 * (w - J.a) * J.ja)
    ((w - J.b) ^ 2 * J.db - 2 * (w - J.b) * J.jb)) using 2 <;>
    congr 1 <;> ring

/-- The denominator of the affine equation at head coordinate `f`,
with level `p`. -/
noncomputable def headCoefficient (f p w : ℝ) : ℝ :=
  (J.shiftPartial w).eval f - p * (w - f) ^ 2

/-- The unique shift on the head level wherever the affine coefficient
is nonzero. -/
noncomputable def headShift (f p w : ℝ) : ℝ :=
  (p * (w - f) ^ 2 * f - (J.curve w 0).eval f) / J.headCoefficient f p w

/-- The affine equation agrees with the original head value after
multiplying by the full outer factor. -/
theorem head_level_equation (f p w β : ℝ) :
    (J.curve w β).eval f = p * outer w β f ↔
      β * J.headCoefficient f p w = p * (w - f) ^ 2 * f - (J.curve w 0).eval f := by
  have h := J.readout_shift_affine (leval f) w β
  change (J.curve w β).eval f = (J.curve w 0).eval f + β * (J.shiftPartial w).eval f at h
  rw [h]
  unfold headCoefficient outer
  constructor <;> intro he <;> linear_combination he

/-- The affine coefficient has a strict sign when the shift partial is
positive and the head is strictly before the lower contacts. -/
theorem head_coefficient_neg (hab : J.a ≠ J.b) {f p w β : ℝ}
    (hle : (J.curve w β).eval f = p * outer w β f)
    (hfβ : 0 < f + β) (hfA : J.doubleContact.eval f ≠ 0)
    (hg : 0 < J.shiftGain w) : J.headCoefficient f p w < 0 := by
  have h := congrArg (eval f) (J.shift_identity hab w β)
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_pow] at h
  rw [show (J.shiftPartial w).coeff 3 = -J.shiftGain w by simp [shiftGain]] at h
  rw [hle] at h
  have he : (f + β) * J.headCoefficient f p w =
      -(J.shiftGain w) * (J.doubleContact.eval f) ^ 2 := by
    unfold headCoefficient outer at *
    linear_combination h
  have hn := mul_neg_of_neg_of_pos (neg_neg_of_pos hg) (sq_pos_of_ne_zero hfA)
  rw [← he] at hn
  by_contra! hnonneg
  exact (mul_nonneg hfβ.le hnonneg).not_gt hn

/-- The explicit branch solves the fixed-head equation wherever its
denominator is nonzero. -/
theorem curve_headShift_level {f p w : ℝ} (hn : J.headCoefficient f p w ≠ 0) :
    (J.curve w (J.headShift f p w)).eval f = p * outer w (J.headShift f p w) f := by
  rw [J.head_level_equation]
  unfold headShift
  exact div_mul_cancel₀ _ hn

/-- Every point on the head level with nonzero affine coefficient is
on the explicit branch. -/
theorem eq_headShift {f p w β : ℝ} (hn : J.headCoefficient f p w ≠ 0)
    (h : (J.curve w β).eval f = p * outer w β f) : β = J.headShift f p w :=
  (eq_div_iff hn).mpr ((J.head_level_equation f p w β).mp h)

private theorem differentiableAt_readout_curve (L : ℝ[X] →ₗ[ℝ] ℝ) (w β : ℝ) :
    DifferentiableAt ℝ (fun s ↦ L (J.curve s β)) w :=
  (J.hasDerivAt_curve L (hasDerivAt_const w β)).differentiableAt

/-- The affine coefficient is differentiable on the entire real axis. -/
theorem differentiable_headCoefficient (f p : ℝ) :
    Differentiable ℝ (J.headCoefficient f p) := by
  intro w
  have h (s : ℝ) :
      (J.shiftPartial s).eval f = (J.curve s 1).eval f - (J.curve s 0).eval f := by
    have h₁ := J.readout_shift_affine (leval f) s 1
    change (J.curve s 1).eval f = (J.curve s 0).eval f + 1 * (J.shiftPartial s).eval f at h₁
    linarith only [h₁]
  unfold headCoefficient
  simp only [h]
  exact ((J.differentiableAt_readout_curve (leval f) w 1).sub
    (J.differentiableAt_readout_curve (leval f) w 0)).sub
    ((((differentiableAt_id (𝕜 := ℝ) (x := w)).sub_const f).pow 2).const_mul p)

/-- The explicit branch is differentiable at every regular point. -/
theorem differentiableAt_headShift {f p w : ℝ} (hn : J.headCoefficient f p w ≠ 0) :
    DifferentiableAt ℝ (J.headShift f p) w := by
  unfold headShift
  have h : DifferentiableAt ℝ (fun s : ℝ ↦ p * (s - f) ^ 2) w :=
    (((differentiableAt_id (𝕜 := ℝ) (x := w)).sub_const f).pow 2).const_mul p
  exact ((h.mul_const f).sub (J.differentiableAt_readout_curve (leval f) w 0)).div
    (J.differentiable_headCoefficient f p w) hn

/-- The explicit head branch has the velocity determined by the fixed
physical level whenever all factors in that equation are nonzero. -/
theorem hasDerivAt_headShift (hab : J.a ≠ J.b) {f p w : ℝ}
    (hn : J.headCoefficient f p w ≠ 0) (hwf : w ≠ f)
    (hfβ : f + J.headShift f p w ≠ 0) (hfA : J.doubleContact.eval f ≠ 0)
    (hg : J.shiftGain w ≠ 0) :
    HasDerivAt (J.headShift f p)
      ((f + J.headShift f p w) * J.lastGain w (J.headShift f p w) /
        ((w - f) * J.shiftGain w)) w := by
  have hβ := (J.differentiableAt_headShift hn).hasDerivAt
  have hC := (J.differentiable_headCoefficient f p w).continuousAt
  have hs := (J.differentiableAt_headShift hn).continuousAt
  have hw : ∀ᶠ s in nhds w, s ≠ f := eventually_ne_nhds hwf
  have hn' := hC.eventually_ne hn
  have hβ' : ∀ᶠ s in nhds w, f + J.headShift f p s ≠ 0 :=
    (continuousAt_const.add hs).eventually_ne hfβ
  have hlevel : (fun s ↦ (J.curve s (J.headShift f p s)).eval f /
      outer s (J.headShift f p s) f) =ᶠ[nhds w] fun _ ↦ p := by
    filter_upwards [hw, hn', hβ'] with s hws hns hbs
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hws)) hbs)).mpr
    exact J.curve_headShift_level hns
  rw [J.head_velocity hab hβ hwf hfβ hfA hg hlevel] at hβ
  exact hβ

end SPR.N7.DirectFiveJets
