import SPR.N7.SinglePoleMidpointFeasible
import SPR.N7.SinglePoleMidpointWidthPath
import SPR.N7.SinglePoleWidthPathTerminal

/-!
# Transporting within one compact midpoint fiber

All width inequalities and the compatibility remain valid
on the segment. The last nonnegative residual on this segment
is either at the transported width or on the real quadratic face.
-/

namespace SPR.N7

open Set

/-- At fixed geometry the two endpoint margin inequalities extend
to the whole segment until the lower quadratic touches its boundary. -/
theorem MidpointFiber.width_path_exit (F : MidpointFiber)
    {z : ℝ} {w W : Fin 4 → ℝ} (hw : (z, w) ∈ F.feasible)
    (hW : W ∈ stdSimplex ℝ (Fin 4)) (hWC : F.compatibility z W = 0)
    (hWT : F.testRead z W ≤ F.charge * F.lateRead z W F.v)
    (hWU : F.top * F.lateRead z W F.v ≤ W 3) :
    ∃ r ∈ Icc (0 : ℝ) 1,
      (z, midpointWidthBlend w W r) ∈ F.feasible ∧
        (r = 1 ∨ let c := F.lateCoefficients z (midpointWidthBlend w W r)
          ¬ (0 < c.2.2 ∧ c.2.1 ^ 2 < 4 * c.2.2 * c.1)) := by
  obtain ⟨⟨⟨⟨⟨hz, hwS⟩, hwC⟩, hwH⟩, hwT⟩, hwU⟩ := hw
  change w ∈ stdSimplex ℝ (Fin 4) at hwS
  change F.compatibility z w = 0 at hwC
  change ∀ t, 0 ≤ F.lateRead z w t at hwH
  change F.testRead z w ≤ F.charge * F.lateRead z w F.v at hwT
  change F.top * F.lateRead z w F.v ≤ w 3 at hwU
  let p (r : ℝ) := F.lateCoefficients z (midpointWidthBlend w W r)
  let a (r : ℝ) := (p r).2.2
  let b (r : ℝ) := (p r).2.1
  let c (r : ℝ) := (p r).1
  have hpoly (r t : ℝ) : a r * t ^ 2 + b r * t + c r =
      F.lateRead z (midpointWidthBlend w W r) t := by
    unfold a b c p MidpointMotionContext.lateRead
    dsimp only
    ring
  obtain ⟨hc, hb, ha⟩ := F.toMidpointMotionContext.continuous_width_path z w W
  have hstart (t : ℝ) : 0 ≤ a 0 * t ^ 2 + b 0 * t + c 0 := by
    rw [hpoly, show midpointWidthBlend w W 0 = w by ext j; simp [midpointWidthBlend]]
    exact hwH t
  obtain ⟨r, hr, hQ, hexit⟩ := singlePole_width_path_terminal ha hb hc hstart
  let Y := midpointWidthBlend w W r
  obtain ⟨hC, hT, hH⟩ := F.toMidpointMotionContext.width_linearity z w W r
  change F.compatibility z Y = _ at hC
  change F.testRead z Y = _ at hT
  change ∀ t, F.lateRead z Y t = _ at hH
  refine ⟨r, hr, ⟨⟨⟨⟨⟨hz, midpointWidthBlend_simplex hwS hW hr.1 hr.2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    hexit⟩
  · change F.compatibility z Y = 0
    rw [hC, hwC, hWC, mul_zero, mul_zero, add_zero]
  · intro t
    exact (hpoly r t) ▸ hQ t
  · change F.testRead z Y ≤ F.charge * F.lateRead z Y F.v
    rw [hT, hH]
    have ht := add_le_add (mul_le_mul_of_nonneg_left hwT (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left hWT hr.1)
    nlinarith only [ht]
  · change F.top * F.lateRead z Y F.v ≤ Y 3
    rw [hH]
    unfold Y midpointWidthBlend
    have ht := add_le_add (mul_le_mul_of_nonneg_left hwU (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left hWU hr.1)
    nlinarith only [ht]

end SPR.N7
