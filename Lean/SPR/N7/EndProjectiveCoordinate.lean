import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Moving the last growth contact to infinity

The common change of variable sends the last positive contact to
infinity. Every earlier root has one explicit factor conversion,
while the last contact contributes the constant factor minus d.
-/

namespace SPR.N7

/-- The increasing projective coordinate below the last contact. -/
noncomputable def growthToProjective (d t : ℝ) : ℝ := d * t / (d - t)

/-- The common affine multiplier of the transformed spectra. -/
noncomputable def growthProjectiveScale (d x : ℝ) : ℝ := 1 + x / d

/-- The inverse coordinate where the common multiplier is nonzero. -/
noncomputable def growthFromProjective (d x : ℝ) : ℝ := x / growthProjectiveScale d x

/-- The positive half-line maps back into the original interval
below the last contact. -/
theorem growthFromProjective_domain {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    0 < growthProjectiveScale d x ∧
      0 ≤ growthFromProjective d x ∧ growthFromProjective d x < d := by
  have hJ : 0 < growthProjectiveScale d x :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx hd.le)
  have hprod : d * growthProjectiveScale d x = d + x := by
    unfold growthProjectiveScale
    field_simp [hd.ne']
  refine ⟨hJ, div_nonneg hx hJ.le, ?_⟩
  apply (div_lt_iff₀ hJ).mpr
  rw [hprod]
  linarith only [hd]

/-- Earlier node order is preserved by the common chart. -/
theorem growthToProjective_strictMonoOn {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (growthToProjective d) (Set.Iio d) := by
  intro p hp q hq hpq
  have hp' : 0 < d - p := sub_pos.mpr hp
  have hq' : 0 < d - q := sub_pos.mpr hq
  unfold growthToProjective
  apply (div_lt_div_iff₀ hp' hq').mpr
  have h := mul_pos (pow_pos hd 2) (sub_pos.mpr hpq)
  nlinarith only [h]

/-- A point strictly before the last contact is recovered by
the inverse chart, with its exact positive multiplier. -/
theorem growthProjective_inverse {d t : ℝ} (hd : 0 < d) (ht : t < d) :
    growthProjectiveScale d (growthToProjective d t) = d / (d - t) ∧
      growthFromProjective d (growthToProjective d t) = t := by
  have hdt := sub_pos.mpr ht
  have hJ : growthProjectiveScale d (growthToProjective d t) = d / (d - t) := by
    unfold growthProjectiveScale growthToProjective
    field_simp [hd.ne', hdt.ne']
    ring
  refine ⟨hJ, ?_⟩
  unfold growthFromProjective
  rw [hJ]
  unfold growthToProjective
  field_simp [hd.ne', hdt.ne']

/-- At a nonterminal node the original linear factor homogenizes
to the true factor in the new coordinate and its original scale. -/
theorem growthProjective_factor {d p x : ℝ} (hd : d ≠ 0) (hp : p ≠ d)
    (hJ : growthProjectiveScale d x ≠ 0) :
    growthProjectiveScale d x * (growthFromProjective d x - p) =
      (1 - p / d) * (x - growthToProjective d p) := by
  unfold growthFromProjective
  rw [mul_sub, mul_div_cancel₀ _ hJ]
  unfold growthProjectiveScale growthToProjective
  field_simp [hd, sub_ne_zero.mpr hp.symm]
  ring

/-- The transformed factor of the last contact is exactly constant. -/
theorem growthProjective_last_factor {d x : ℝ} (hd : d ≠ 0)
    (hJ : growthProjectiveScale d x ≠ 0) :
    growthProjectiveScale d x * (growthFromProjective d x - d) = -d := by
  unfold growthFromProjective
  rw [mul_sub, mul_div_cancel₀ _ hJ]
  unfold growthProjectiveScale
  field_simp [hd]
  ring

end SPR.N7

/-!
# Preserving the strict baseline at the three reference poles

Each squared amplitude gains the same positive constant and the
square of its own projective multiplier. The transformed node
difference gains exactly the two reference multipliers.
-/

namespace SPR.N7

/-- A strict four-contact baseline keeps its sign after the actual
single-pole projective change of frequency. -/
theorem growthProjective_strict_price {d u v γ z₀ z₁ z₂ : ℝ}
    (hd : 0 < d) (huv : u < v) (hvd : v < d) (hγ : 0 < γ)
    (hprice : (v - u) * Real.sqrt z₀ + v * Real.sqrt z₁ < u * Real.sqrt z₂) :
    let u' := growthToProjective d u
    let v' := growthToProjective d v
    let Ju := growthProjectiveScale d u'
    let Jv := growthProjectiveScale d v'
    (v' - u') * Real.sqrt (γ * z₀) + v' * Real.sqrt (γ * Ju ^ 2 * z₁) <
      u' * Real.sqrt (γ * Jv ^ 2 * z₂) := by
  let u' := growthToProjective d u
  let v' := growthToProjective d v
  let Ju := growthProjectiveScale d u'
  let Jv := growthProjectiveScale d v'
  have hud := huv.trans hvd
  have hdu := sub_pos.mpr hud
  have hdv := sub_pos.mpr hvd
  have heu : Ju = d / (d - u) := (growthProjective_inverse hd hud).1
  have hev : Jv = d / (d - v) := (growthProjective_inverse hd hvd).1
  have hJu : 0 < Ju := by rw [heu]; exact div_pos hd hdu
  have hJv : 0 < Jv := by rw [hev]; exact div_pos hd hdv
  have hu' : u' = u * Ju := by rw [heu]; unfold u' growthToProjective; ring
  have hv' : v' = v * Jv := by rw [hev]; unfold v' growthToProjective; ring
  have hdiff : v' - u' = (v - u) * Ju * Jv := by
    rw [hu', hv', heu, hev]
    field_simp [hdu.ne', hdv.ne']
    ring
  have hs₀ : Real.sqrt (γ * z₀) = Real.sqrt γ * Real.sqrt z₀ := Real.sqrt_mul hγ.le _
  have hs {t z : ℝ} (ht : 0 < t) :
      Real.sqrt (γ * t ^ 2 * z) = Real.sqrt γ * t * Real.sqrt z := by
    rw [Real.sqrt_mul (mul_nonneg hγ.le (sq_nonneg t)), Real.sqrt_mul hγ.le, Real.sqrt_sq ht.le]
  have hmul := mul_lt_mul_of_pos_left hprice
    (mul_pos (mul_pos (Real.sqrt_pos.mpr hγ) hJu) hJv)
  change (v' - u') * Real.sqrt (γ * z₀) + v' * Real.sqrt (γ * Ju ^ 2 * z₁) <
    u' * Real.sqrt (γ * Jv ^ 2 * z₂)
  rw [hdiff, hs₀, hs hJu, hs hJv, hu', hv']
  nlinarith only [hmul]

end SPR.N7
