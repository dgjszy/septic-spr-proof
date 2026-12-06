import SPR.N7.DirectFiveHeadLevel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity along a regular fixed-head interval

The shift and gain both increase with the last-root coordinate while
the two partial gains are positive. Relative spectral values at and
above the head are nondecreasing up to the moving last root.
-/

namespace SPR.N7.DirectFiveJets

open Polynomial Set

variable (J : DirectFiveJets)

/-- The relative test value before the moving last root. -/
noncomputable def relative (f p t w : ℝ) : ℝ :=
  (J.curve w (J.headShift f p w)).eval t / outer w (J.headShift f p w) t

/-- The regularity and strict signs used for transport with the head fixed. -/
structure RegularHead (f p w : ℝ) : Prop where
  head_lt : f < w
  shift_pos : 0 < J.headShift f p w
  coefficient_ne : J.headCoefficient f p w ≠ 0
  shift_gain_pos : 0 < J.shiftGain w
  last_gain_pos : 0 < J.lastGain w (J.headShift f p w)

/-- The explicit shift has strictly positive derivative throughout the
regular root window. -/
theorem RegularHead.shift_deriv_pos {f p w : ℝ} (H : J.RegularHead f p w)
    (hab : J.a ≠ J.b) (hf : 0 < f) (hA : J.doubleContact.eval f ≠ 0) :
    0 < deriv (J.headShift f p) w := by
  have hb := add_pos hf H.shift_pos
  have hd := J.hasDerivAt_headShift hab H.coefficient_ne H.head_lt.ne' hb.ne' hA
    H.shift_gain_pos.ne'
  rw [hd.deriv]
  exact div_pos (mul_pos hb H.last_gain_pos)
    (mul_pos (sub_pos.mpr H.head_lt) H.shift_gain_pos)

/-- The gain decreases when the last root is moved to the left within
the same regular component. -/
theorem RegularHead.gain_deriv_pos {f p w : ℝ} (H : J.RegularHead f p w)
    (hab : J.a ≠ J.b) (hf : 0 < f) (hA : J.doubleContact.eval f ≠ 0) :
    ∃ d > 0, HasDerivAt (fun s ↦ J.gain s (J.headShift f p s)) d w := by
  have hb := add_pos hf H.shift_pos
  have hd := J.hasDerivAt_headShift hab H.coefficient_ne H.head_lt.ne' hb.ne' hA
    H.shift_gain_pos.ne'
  refine ⟨_, div_pos (mul_pos H.last_gain_pos (add_pos (hf.trans H.head_lt) H.shift_pos))
    (sub_pos.mpr H.head_lt), ?_⟩
  exact J.hasDerivAt_fixed_head_gain hd H.head_lt.ne' H.shift_gain_pos.ne' rfl

/-- The relative value at a fixed coordinate at or above the head,
before the last root, can only decrease along leftward transport. -/
theorem RegularHead.relative_deriv_nonneg {f p w t : ℝ} (H : J.RegularHead f p w)
    (hab : J.a ≠ J.b) (hf : 0 < f) (hA : J.doubleContact.eval f ≠ 0)
    (hft : f ≤ t) (htw : t < w) :
    ∃ d ≥ 0, HasDerivAt (J.relative f p t) d w := by
  have hb := add_pos hf H.shift_pos
  have htb := add_pos (hf.trans_le hft) H.shift_pos
  have hd := J.hasDerivAt_headShift hab H.coefficient_ne H.head_lt.ne' hb.ne' hA
    H.shift_gain_pos.ne'
  have hout : 0 < outer w (J.headShift f p w) t :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr htw)) htb
  have hnum : 0 ≤ J.lastGain w (J.headShift f p w) * (w + J.headShift f p w) * (t - f) :=
    mul_nonneg (mul_pos H.last_gain_pos (add_pos (hf.trans H.head_lt) H.shift_pos)).le
      (sub_nonneg.mpr hft)
  have hden := mul_pos (mul_pos (sub_pos.mpr htw) (sub_pos.mpr H.head_lt)) htb
  refine ⟨_, mul_nonneg (div_nonneg (sq_nonneg (J.doubleContact.eval t)) hout.le)
    (div_nonneg hnum hden.le), ?_⟩
  exact J.hasDerivAt_fixed_head_relative hab hd htw.ne' H.head_lt.ne' htb.ne'
    H.shift_gain_pos.ne' rfl

/-- The shift and gain are strictly increasing on any convex interval
that stays in the regular root window. -/
theorem shift_gain_strictMonoOn {f p : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (H : ∀ w ∈ S, J.RegularHead f p w)
    (hab : J.a ≠ J.b) (hf : 0 < f) (hA : J.doubleContact.eval f ≠ 0) :
    StrictMonoOn (J.headShift f p) S ∧
      StrictMonoOn (fun s ↦ J.gain s (J.headShift f p s)) S := by
  constructor
  · apply strictMonoOn_of_deriv_pos hS
    · intro w hw
      exact (J.differentiableAt_headShift (H w hw).coefficient_ne).continuousAt.continuousWithinAt
    · intro w hw
      exact (H w (interior_subset hw)).shift_deriv_pos J hab hf hA
  · apply strictMonoOn_of_deriv_pos hS
    · intro w hw
      obtain ⟨_, _, h⟩ := (H w hw).gain_deriv_pos J hab hf hA
      exact h.continuousAt.continuousWithinAt
    · intro w hw
      obtain ⟨d, hd, he⟩ := (H w (interior_subset hw)).gain_deriv_pos J hab hf hA
      rwa [he.deriv]

/-- For a fixed coordinate before every last root on the interval, the
relative values are monotone on the same regular component. -/
theorem relative_monoOn {f p t : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (H : ∀ w ∈ S, J.RegularHead f p w)
    (hab : J.a ≠ J.b) (hf : 0 < f) (hA : J.doubleContact.eval f ≠ 0)
    (hft : f ≤ t) (htw : ∀ w ∈ S, t < w) :
    MonotoneOn (J.relative f p t) S := by
  have hd (w : ℝ) (hw : w ∈ S) :=
    (H w hw).relative_deriv_nonneg J hab hf hA hft (htw w hw)
  apply monotoneOn_of_deriv_nonneg hS
  · intro w hw
    obtain ⟨_, _, he⟩ := hd w hw
    exact he.continuousAt.continuousWithinAt
  · intro w hw
    obtain ⟨_, _, he⟩ := hd w (interior_subset hw)
    exact he.differentiableAt.differentiableWithinAt
  · intro w hw
    obtain ⟨_, hp, he⟩ := hd w (interior_subset hw)
    rwa [he.deriv]

end SPR.N7.DirectFiveJets
