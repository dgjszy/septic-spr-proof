import SPR.N7.DirectFiveVariation
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Derivatives on the fixed physical head level

The Hermite identities give a common double-contact factor in the
relative variation. Constancy of the head test then determines the
negative-root velocity and the sign of the gain velocity.
-/

namespace SPR.N7.DirectFiveJets

open Polynomial

variable (J : DirectFiveJets)

/-- The factor containing the two moving outer roots. -/
def outer (w β t : ℝ) : ℝ := (w - t) ^ 2 * (t + β)

/-- The partial gain for displacement of the last root. -/
noncomputable def lastGain (w β : ℝ) : ℝ := -(J.lastPartial w β).coeff 3

/-- The partial gain for displacement of the negative-root parameter. -/
noncomputable def shiftGain (w : ℝ) : ℝ := -(J.shiftPartial w).coeff 3

/-- The cubic gain velocity on an arbitrary differentiable parameter path. -/
theorem hasDerivAt_gain {β : ℝ → ℝ} {w d : ℝ} (hβ : HasDerivAt β d w) :
    HasDerivAt (fun s ↦ J.gain s (β s))
      (J.lastGain w (β w) + d * J.shiftGain w) w := by
  have h := (J.hasDerivAt_curve (lcoeff ℝ 3) hβ).neg
  change HasDerivAt (fun s ↦ J.gain s (β s))
    (-((J.lastPartial w (β w)).coeff 3 + d * (J.shiftPartial w).coeff 3)) w at h
  convert h using 1
  unfold lastGain shiftGain
  ring

/-- The relative derivative factors through the squared double-contact
factor for any interior differentiable shift path. -/
theorem hasDerivAt_relative (hab : J.a ≠ J.b) {β : ℝ → ℝ} {w d t : ℝ}
    (hβ : HasDerivAt β d w) (hwt : w ≠ t) (htβ : t + β w ≠ 0) :
    HasDerivAt (fun s ↦ (J.curve s (β s)).eval t / outer s (β s) t)
      ((J.doubleContact.eval t) ^ 2 / outer w (β w) t *
        (J.lastGain w (β w) / (w - t) - d * J.shiftGain w / (t + β w))) w := by
  have hP := J.hasDerivAt_curve (leval t) hβ
  have hD := (((hasDerivAt_id w).sub_const t).pow 2).mul (hβ.const_add t)
  have hd : outer w (β w) t ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hwt)) htβ
  have hquot := hP.div hD hd
  convert hquot using 1
  norm_num only [leval_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change _ =
    (((J.lastPartial w (β w)).eval t + d * (J.shiftPartial w).eval t) *
      outer w (β w) t - (J.curve w (β w)).eval t *
      (2 * (w - t) * 1 * (t + β w) + (w - t) ^ 2 * d)) /
      (outer w (β w) t) ^ 2
  have hl := congrArg (eval t) (J.last_identity hab w (β w))
  have hs := congrArg (eval t) (J.shift_identity hab w (β w))
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, eval_pow] at hl hs
  change (w - t) * (J.lastPartial w (β w)).eval t - 2 * (J.curve w (β w)).eval t =
    J.lastGain w (β w) * (J.doubleContact.eval t) ^ 2 at hl
  rw [show (J.shiftPartial w).coeff 3 = -J.shiftGain w by simp [shiftGain]] at hs
  have hnum :
      ((J.lastPartial w (β w)).eval t + d * (J.shiftPartial w).eval t) *
          outer w (β w) t - (J.curve w (β w)).eval t *
          (2 * (w - t) * 1 * (t + β w) + (w - t) ^ 2 * d) =
      (w - t) * (J.doubleContact.eval t) ^ 2 *
        ((t + β w) * J.lastGain w (β w) - (w - t) * d * J.shiftGain w) := by
    unfold outer
    linear_combination (w - t) * (t + β w) * hl + (w - t) ^ 2 * d * hs
  rw [hnum]
  unfold outer
  field_simp [sub_ne_zero.mpr hwt, htβ]

/-- On the fixed-head level, the shift velocity is determined by the two
gain partials and the head coordinate. -/
theorem head_velocity (hab : J.a ≠ J.b) {β : ℝ → ℝ} {w d f p : ℝ}
    (hβ : HasDerivAt β d w) (hwf : w ≠ f) (hfβ : f + β w ≠ 0)
    (hfA : J.doubleContact.eval f ≠ 0) (hshift : J.shiftGain w ≠ 0)
    (hlevel : (fun s ↦ (J.curve s (β s)).eval f / outer s (β s) f) =ᶠ[nhds w]
      fun _ ↦ p) :
    d = (f + β w) * J.lastGain w (β w) / ((w - f) * J.shiftGain w) := by
  have hrel := J.hasDerivAt_relative hab hβ hwf hfβ
  have hconst := (hasDerivAt_const w p).congr_of_eventuallyEq hlevel
  have hzero := hrel.unique hconst
  have houter : outer w (β w) f ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hwf)) hfβ
  have hfactor := (mul_eq_zero.mp hzero).resolve_left
    (div_ne_zero (pow_ne_zero _ hfA) houter)
  field_simp [sub_ne_zero.mpr hwf, hfβ] at hfactor
  apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hwf) hshift)).mpr
  linear_combination -hfactor

/-- The relative motion on a fixed-head path has exactly the factor
`t - f`, so the head separates the opposite signs of the motion. -/
theorem hasDerivAt_fixed_head_relative (hab : J.a ≠ J.b) {β : ℝ → ℝ} {w d f t : ℝ}
    (hβ : HasDerivAt β d w) (hwt : w ≠ t) (hwf : w ≠ f)
    (htβ : t + β w ≠ 0) (hshift : J.shiftGain w ≠ 0)
    (hd : d = (f + β w) * J.lastGain w (β w) / ((w - f) * J.shiftGain w)) :
    HasDerivAt (fun s ↦ (J.curve s (β s)).eval t / outer s (β s) t)
      ((J.doubleContact.eval t) ^ 2 / outer w (β w) t *
        (J.lastGain w (β w) * (w + β w) * (t - f) /
          ((w - t) * (w - f) * (t + β w)))) w := by
  convert J.hasDerivAt_relative hab hβ hwt htβ using 1
  rw [hd, direct_five_fixed_head_variation hwt hwf htβ hshift]

/-- The total gain variation on a fixed-head path keeps the sign of the
last-root partial in the strict root window. -/
theorem hasDerivAt_fixed_head_gain {β : ℝ → ℝ} {w d f : ℝ}
    (hβ : HasDerivAt β d w) (hwf : w ≠ f) (hshift : J.shiftGain w ≠ 0)
    (hd : d = (f + β w) * J.lastGain w (β w) / ((w - f) * J.shiftGain w)) :
    HasDerivAt (fun s ↦ J.gain s (β s))
      (J.lastGain w (β w) * (w + β w) / (w - f)) w := by
  convert J.hasDerivAt_gain hβ using 1
  rw [hd]
  field_simp [sub_ne_zero.mpr hwf, hshift]
  ring

end SPR.N7.DirectFiveJets
