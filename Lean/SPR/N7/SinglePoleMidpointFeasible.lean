import SPR.N7.SinglePoleMidpointSpectrum
import SPR.N7.SinglePoleConjugateFiber

/-!
# The compact midpoint constraints yield an exact strict chart

The closed contact window is allowed solely during minimization.
With a positive late reading and a positive relative cubic width,
the contact-boundary obstruction gives the open physical window.
-/

namespace SPR.N7

open Polynomial Set

/-- Fixed geometry and strict relative margins of a midpoint
minimization, with the contact motion anchored at the source. -/
structure MidpointFiber extends MidpointMotionContext where
  x_pos : 0 < x
  x_half : x < 1 / 2
  v_one : v < 1
  τ_half : τ < 1 / 2
  contact_interior : ∃ t, 1 / 2 < t ∧ t < v ∧ singlePoleContactFamily τ v xmax t < 0
  lower_endpoint : xmin = (v - 1 / 2) * (1 / 2 - τ) / (1 - 1 / 2)
  charge_neg : charge < 0
  top_pos : 0 < top

/-- The ordinary coefficient vector in the simplex is the same
polynomial width and has nonnegative coefficients at every index. -/
theorem midpointWidthPolynomial_coeff_nonneg {w : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (i : ℕ) : 0 ≤ (midpointWidthPolynomial w).coeff i := by
  by_cases hi : i < 4
  · let j : Fin 4 := ⟨i, hi⟩
    change 0 ≤ (midpointWidthPolynomial w).coeff j.val
    rw [midpointWidthPolynomial_coeff]
    exact hw.1 j
  · rw [coeff_eq_zero_of_natDegree_lt ((midpointWidthPolynomial_degree w).trans_lt
      (by omega : 3 < i))]

/-- A feasible compact point reconstructs an actual midpoint
exit with the same geometry and both strict relative margins. -/
theorem MidpointFiber.to_exit (F : MidpointFiber) (z : ℝ) (w : Fin 4 → ℝ)
    (hz : (z, w) ∈ F.feasible) :
    ∃ E : SinglePoleMotionExit,
      E.x = F.x ∧ E.u = 1 / 2 ∧ E.v = F.v ∧
      E.U = midpointWidthPolynomial w ∧
      (∀ t, singlePoleContactFamily F.τ F.v z t = (t - E.l) * (t - E.m)) ∧
      0 < E.H.eval E.v ∧ E.N.eval E.x ≤ F.charge * E.H.eval E.v ∧
      F.top * E.H.eval E.v ≤ E.U.coeff 3 ∧
      ∀ t, F.lateRead z w t = E.H.eval t := by
  obtain ⟨⟨⟨⟨⟨hz, hw⟩, hcomp⟩, hHn⟩, htest⟩, htop⟩ := hz
  change w ∈ stdSimplex ℝ (Fin 4) at hw
  change F.compatibility z w = 0 at hcomp
  change ∀ t, 0 ≤ F.lateRead z w t at hHn
  change F.testRead z w ≤ F.charge * F.lateRead z w F.v at htest
  change F.top * F.lateRead z w F.v ≤ w 3 at htop
  obtain ⟨t, htu, htv, ht⟩ := F.contact_interior
  have hzb : (F.v - 1 / 2) * (1 / 2 - F.τ) / (1 - 1 / 2) ≤ z :=
    F.lower_endpoint ▸ hz.1
  let r := singlePoleContactFamilyRoots F.τ F.v z
  obtain ⟨hl, hlt, htm, hmv, hgeom⟩ :=
    singlePoleContactFamily_roots F.τ_half htu htv F.v_one hzb hz.2 ht
  change (1 / 2 : ℝ) ≤ r.1 at hl
  change r.1 < t at hlt
  change t < r.2 at htm
  change r.2 < F.v at hmv
  have h₁ : F.x < 1 := F.x_half.trans (htu.trans (htv.trans F.v_one))
  obtain ⟨H, I, N, hh, hi, hn, hs, hp, _, hlv, hnx, hHv⟩ :=
    F.toMidpointMotionContext.read_spectrum hl (hlt.trans htm) hmv F.v_one h₁ hgeom hw hcomp
  let U := midpointWidthPolynomial w
  have hc₃ : U.coeff 3 = w 3 := midpointWidthPolynomial_coeff w (3 : Fin 4)
  rw [hlv F.v, ← hc₃] at htop
  rw [hlv F.v, hnx] at htest
  have hu : 0 < U.coeff 3 := by
    exact (mul_pos F.top_pos hHv).trans_le htop
  have hH (s : ℝ) : 0 ≤ H.eval s := (hlv s) ▸ hHn s
  have hneg : N.eval F.x < 0 :=
    htest.trans_lt (mul_neg_of_neg_of_pos F.charge_neg hHv)
  have hU := midpointWidthPolynomial_degree w
  have hUn := midpointWidthPolynomial_coeff_nonneg hw
  have hul : (1 / 2 : ℝ) < r.1 := by
    rcases eq_or_lt_of_le hl with he | he
    · have hpos := motionWidth_pos hU hUn hu (show 0 < r.1 by linarith only [hl])
      rw [he] at hs
      exact (singlePole_contact_boundary_impossible (by linarith only [hl])
        (hlt.trans (htm.trans hmv)) (hlt.trans (htm.trans (hmv.trans F.v_one))) hpos hH hs).elim
    · exact he
  let E : SinglePoleMotionExit :=
    ⟨F.x, 1 / 2, r.1, r.2, F.v, F.x_pos, F.x_half, le_rfl, hul, hlt.trans htm, hmv, F.v_one,
      H, I, U, N, hh, hi, hU, hn, hH, hUn, hu, midpointWidthPolynomial_at_one w hw,
      hs, hp, hneg, Or.inl rfl⟩
  exact ⟨E, rfl, rfl, rfl, rfl, hgeom, hHv, htest, htop, hlv⟩

end SPR.N7
