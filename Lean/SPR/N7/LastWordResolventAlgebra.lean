import Mathlib.Tactic

/-!
# The exact rational sums in the five lower-source prices

Taking a divided difference at a true source root attaches
one denominator to every residue. The same computation gives
the strict chord inequality on intervals avoiding every pole.
-/

namespace SPR.N7

/-- A finite sum of the stated residues over shifted real poles. -/
noncomputable def lastWordResolvent (p m : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ i, m i / (t - p i)

/-- The exact difference of two true resolvent values. -/
theorem lastWordResolvent_sub (p m : Fin 3 → ℝ) {t s : ℝ}
    (ht : ∀ i, t ≠ p i) (hs : ∀ i, s ≠ p i) :
    lastWordResolvent p m t - lastWordResolvent p m s =
      (s - t) * lastWordResolvent p (fun i ↦ m i / (s - p i)) t := by
  unfold lastWordResolvent
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [sub_ne_zero.mpr (ht i), sub_ne_zero.mpr (hs i)]
  ring

/-- A strictly interior chord of a signed resolvent is strictly
above its graph whenever each residue has the sign of its pole
denominator on the entire chord. -/
theorem lastWordResolvent_strict_chord (p m : Fin 3 → ℝ) {u v x : ℝ}
    (hux : u < x) (hxv : x < v)
    (hu : ∀ i, u ≠ p i) (hx : ∀ i, x ≠ p i) (hv : ∀ i, v ≠ p i)
    (hsign : ∀ i, 0 < m i / ((u - p i) * (x - p i) * (v - p i))) :
    (v - u) * lastWordResolvent p m x <
      (v - x) * lastWordResolvent p m u + (x - u) * lastWordResolvent p m v := by
  have hfv : 0 < (x - u) * (v - x) * (v - u) :=
    mul_pos (mul_pos (sub_pos.mpr hux) (sub_pos.mpr hxv)) (sub_pos.mpr (hux.trans hxv))
  have he :
      (v - x) * lastWordResolvent p m u + (x - u) * lastWordResolvent p m v -
        (v - u) * lastWordResolvent p m x =
      (x - u) * (v - x) * (v - u) *
        (∑ i, m i / ((u - p i) * (x - p i) * (v - p i))) := by
    unfold lastWordResolvent
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [sub_ne_zero.mpr (hu i), sub_ne_zero.mpr (hx i), sub_ne_zero.mpr (hv i)]
    ring
  apply sub_pos.mp
  rw [he]
  exact mul_pos hfv (Finset.sum_pos (fun i _ ↦ hsign i) Finset.univ_nonempty)

/-- A value above one of the endpoints of a strict chord
forces the other endpoint to be above the first one. -/
theorem lastWordResolvent_endpoint_lt_of_chord {u v x F₀ Fx F₁ : ℝ} (hux : u < x)
    (hxv : x < v) (hfx : F₀ < Fx)
    (hchord : (v - u) * Fx < (v - x) * F₀ + (x - u) * F₁) : F₀ < F₁ := by
  by_contra! h
  have h₀ := mul_le_mul_of_nonneg_left h (sub_pos.mpr hux).le
  have h₁ := mul_lt_mul_of_pos_left hfx (sub_pos.mpr (hux.trans hxv))
  nlinarith only [h₀, h₁, hchord]

/-- The version with the high value compared to the right endpoint. -/
theorem lastWordResolvent_right_lt_of_chord {u v x F₀ Fx F₁ : ℝ} (hux : u < x)
    (hxv : x < v) (hfx : F₁ < Fx)
    (hchord : (v - u) * Fx < (v - x) * F₀ + (x - u) * F₁) : F₁ < F₀ := by
  by_contra! h
  have h₀ := mul_le_mul_of_nonneg_left h (sub_pos.mpr hxv).le
  have h₁ := mul_lt_mul_of_pos_left hfx (sub_pos.mpr (hux.trans hxv))
  nlinarith only [h₀, h₁, hchord]

end SPR.N7
