import SPR.N7.ReferenceRootEvents
import SPR.N7.ComparisonAxes
import SPR.N7.EventSigns

/-!
# Exact comparison-axis signs for the reference polynomial

Positive scaling in the physical-origin reduction keeps the same
signs, including a zero axis value. Away from the positive reference
roots the lifted phase lies in a unique open quadrant. At a reference
root precisely the crossing coordinate is zero.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound EventSign

noncomputable section

local notation "quarter" => (Real.pi / 2)

/-- Both reduced reference axes keep the signs of the original axes at
a positive sample, including at a vanishing coordinate. -/
theorem comparisonAxis_signs {b : ℝ[X]} {x : ℝ} (hx : 0 < x) :
    ofReal ((comparisonEven b).eval x) = ofReal ((evenAxis b).eval x) ∧
      ofReal ((comparisonOdd b).eval x) = ofReal ((oddAxis b).eval x) := by
  by_cases hb : b.coeff 0 = 0
  · constructor
    · rw [evenAxis_eval_zero_case hb, ofReal_mul_pos hx]
    · simp [comparisonOdd, hb]
  · constructor
    · simp [comparisonEven, hb]
    · simp [comparisonOdd, hb, ofReal_mul_pos hx]

private theorem quadrantSigns_from_negative (r : ℕ) :
    quadrantSigns r = (if quadrantEvenNegative r then .neg else .pos,
      if quadrantOddNegative r then .neg else .pos) := by
  unfold quadrantSigns quadrantEvenNegative quadrantOddNegative
  have hm := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r % 4 <;> decide

/-- The trigonometric signs agree with the finite quadrant table. -/
theorem InPhaseCell.eventSigns {r : ℕ} {θ : ℝ} (h : InPhaseCell r θ) :
    (ofReal (Real.cos θ), ofReal (Real.sin θ)) = quadrantSigns r := by
  obtain ⟨he, ho, hc, hs⟩ := h.trig_signs_ne_zero
  rw [ofReal_of_nonzero hc, ofReal_of_nonzero hs, he, ho, quadrantSigns_from_negative]

/-- The comparison program's zeroed signs at the upper boundary of a
quadrant. -/
def referenceBoundarySigns (r : ℕ) : EventSign × EventSign :=
  let (e, o) := quadrantSigns r
  if (quadrantSigns (r + 1)).1 != e then (.zero, o) else (e, .zero)

private theorem referenceBoundarySigns_trig (r : ℕ) :
    (ofReal (Real.cos (((r + 1 : ℕ) : ℝ) * quarter)),
      ofReal (Real.sin (((r + 1 : ℕ) : ℝ) * quarter))) = referenceBoundarySigns r := by
  have hcast : (r : ℝ) = (r % 4 : ℕ) + 4 * (r / 4 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div r 4).symm
  have hangle : ((r + 1 : ℕ) : ℝ) * quarter =
      ((r % 4 + 1 : ℕ) : ℝ) * quarter + (r / 4 : ℕ) * (2 * Real.pi) := by
    push_cast
    linarith only [congrArg (fun t : ℝ ↦ t * quarter) hcast]
  rw [hangle, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  unfold referenceBoundarySigns quadrantSigns
  rw [Nat.add_mod r 1 4]
  have hm := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r % 4
  · norm_num [ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> decide
  · norm_num [ofReal, show (2 : ℝ) * quarter = Real.pi by ring] <;> decide
  · norm_num [ofReal, show (3 : ℝ) * quarter = Real.pi + quarter by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> decide
  · norm_num [ofReal, show (4 : ℝ) * quarter = 2 * Real.pi by ring,
      show 2 * Real.pi = (2 : ℕ) * Real.pi by norm_num, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi] <;> decide

private theorem reference_signs_from_angle {b : ℝ[X]} (B : ReferencePhase b)
    {w : ℝ} (hw : 0 < w) :
    (ofReal ((comparisonEven b).eval (w ^ 2)), ofReal ((comparisonOdd b).eval (w ^ 2))) =
      (ofReal (Real.cos (B.angle w)), ofReal (Real.sin (B.angle w))) := by
  obtain ⟨he, ho⟩ := comparisonAxis_signs (b := b) (sq_pos_of_pos hw)
  obtain ⟨hE, hO⟩ := axis_values_of_phase hw (B.value w)
  rw [he, ho, hE, hO, ofReal_mul_pos (B.amplitude_pos hw),
    ofReal_mul_pos (div_pos (B.amplitude_pos hw) hw)]

/-- At an open-cell sample the actual reference signs are precisely the
ones used by a finite search state. -/
theorem ReferencePhase.comparison_signs_on_cell {b : ℝ[X]} (B : ReferencePhase b)
    {w : ℝ} (hw : 0 < w) {r : ℕ} (h : InPhaseCell r (B.angle w)) :
    (ofReal ((comparisonEven b).eval (w ^ 2)), ofReal ((comparisonOdd b).eval (w ^ 2))) =
      quadrantSigns r :=
  (reference_signs_from_angle B hw).trans h.eventSigns

/-- At a reference crossing the actual reduced axes have the boundary
signs of the preceding quadrant. -/
theorem ReferencePhase.comparison_signs_at_root {b : ℝ[X]} (B : ReferencePhase b)
    (i : Fin B.rootCount) :
    (ofReal ((comparisonEven b).eval (B.rootEvent i)),
      ofReal ((comparisonOdd b).eval (B.rootEvent i))) =
      referenceBoundarySigns (B.rootLevel i - 1) := by
  have hx := B.rootEvent_pos i
  have h := reference_signs_from_angle B (Real.sqrt_pos.mpr hx)
  rw [Real.sq_sqrt hx.le, B.rootEvent_angle] at h
  have hi : 0 < B.rootLevel i := by unfold ReferencePhase.rootLevel; omega
  rwa [← Nat.sub_add_cancel (Nat.succ_le_of_lt hi), referenceBoundarySigns_trig] at h

/-- Every positive sample away from the reference roots is in the open
cell indexed by the floor of its lifted phase. -/
theorem ReferencePhase.openCell_of_no_root {b : ℝ[X]} (B : ReferencePhase b)
    (hb : 2 ≤ b.natDegree) {x : ℝ} (hx : 0 < x)
    (hroot : ∀ i, x ≠ B.rootEvent i) :
    InPhaseCell (phaseCell (B.angle (Real.sqrt x))) (B.angle (Real.sqrt x)) := by
  let A := B.angle (Real.sqrt x)
  let r := phaseCell A
  let lo : ℕ := if B.origin then 1 else 0
  have hq := Real.pi_div_two_pos
  have hdeg : B.core.natDegree + lo = b.natDegree := B.core_degree
  have ⟨hlo, hhi⟩ := B.angle_bounds hb (Real.sqrt_pos.mpr hx)
  have hA : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg lo) hq.le).trans hlo.le
  have hr : (r : ℝ) * quarter ≤ A :=
    (le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hA hq.le))
  refine ⟨lt_of_le_of_ne hr ?_, (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)⟩
  intro h
  have hbefore : lo < r := by
    rw [← h] at hlo
    exact_mod_cast (lt_of_mul_lt_mul_right hlo hq.le)
  have hafter : r < b.natDegree := by
    rw [← h] at hhi
    exact_mod_cast (lt_of_mul_lt_mul_right hhi hq.le)
  let i : Fin B.rootCount := ⟨r - lo - 1, by unfold ReferencePhase.rootCount; omega⟩
  have hlevel : B.rootLevel i = r := by
    change r - lo - 1 + 1 + lo = r
    omega
  have hphase : B.angle (Real.sqrt (B.rootEvent i)) = A := by
    rw [B.rootEvent_angle, hlevel, h]
  have hcore : 0 < B.core.natDegree := by omega
  have hsqrt := (B.angle_strictMono hcore).injective hphase
  have heq := congrArg (fun y : ℝ ↦ y ^ 2) hsqrt
  change (Real.sqrt (B.rootEvent i)) ^ 2 = (Real.sqrt x) ^ 2 at heq
  rw [Real.sq_sqrt (B.rootEvent_pos i).le, Real.sq_sqrt hx.le] at heq
  exact hroot i heq.symm

end

end SPR.N7
