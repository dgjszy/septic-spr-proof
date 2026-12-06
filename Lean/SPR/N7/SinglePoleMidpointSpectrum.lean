import SPR.N7.SinglePoleMidpointActualReadout
import SPR.N7.SinglePoleMidpointLateMass

/-!
# Reconstructing a midpoint sample from compact coordinates

Every compatible point in the closed contact and width domain
has an exact spectrum and an exact quadratic price. The late
evaluation is strictly positive across this closed domain.
-/

namespace SPR.N7

open Polynomial Finset

/-- The elementary readout on a compatible midpoint fiber gives
the three actual polynomials and a positive late evaluation. -/
theorem MidpointMotionContext.read_spectrum (P : MidpointMotionContext)
    {z l m : ℝ} {w : Fin 4 → ℝ}
    (hl : 1 / 2 ≤ l) (hlm : l < m) (hmv : m < P.v) (hv : P.v < 1) (hx : P.x < 1)
    (hgeom : ∀ t, singlePoleContactFamily P.τ P.v z t = (t - l) * (t - m))
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (hc : P.compatibility z w = 0) :
    let U := midpointWidthPolynomial w
    ∃ H I N : ℝ[X],
      H.natDegree ≤ 2 ∧ I.natDegree ≤ 2 ∧ N.natDegree ≤ 2 ∧
      (1 - X) ^ 2 * H + singlePoleReference (1 / 2) P.v * U = singlePoleContactPair l m ^ 2 * I ∧
      (let G := singlePoleContactPair l m
       let a := G.eval 1
       C a * (G * I) - singlePoleReference (1 / 2) P.v * singlePoleAffine (a * I.coeff 2) =
        (1 - X) * N) ∧
      (∀ t, P.earlyRead z w t = I.eval t) ∧
      (∀ t, P.lateRead z w t = H.eval t) ∧ P.testRead z w = N.eval P.x ∧
      0 < H.eval P.v := by
  let U := midpointWidthPolynomial w
  have hl₀ : 0 < l := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le hl
  let B : SinglePoleMotionParameters :=
    ⟨l, m, hl₀, hlm, hmv.trans hv, w 0, w 1, w 2, w 3, hw.1 0, hw.1 1, hw.1 2, hw.1 3,
      Fin.sum_univ_four w ▸ hw.2⟩
  have hwidth (j : Fin 4) : U.coeff j.val = w j := midpointWidthPolynomial_coeff w j
  have hU := midpointWidthPolynomial_degree w
  have hnorm := midpointWidthPolynomial_at_one w hw
  have hbal : B.balance (1 / 2) P.v = 0 :=
    (P.balance_iff_compatibility hl₀ hlm (hmv.trans hv) hgeom hw).mp hc
  obtain ⟨hi, hh, hs⟩ := singlePole_reconstruct_spectrum B hU hnorm (hwidth 1)
    (hwidth 2) (hwidth 3) hbal
  let I := singlePoleEarlyFromWidth (1 / 2) l m P.v U
  let H := singlePoleLateFromWidth (1 / 2) l m P.v U
  change I.natDegree ≤ 2 at hi
  change H.natDegree ≤ 2 at hh
  change (1 - X) ^ 2 * H + singlePoleReference (1 / 2) P.v * U =
    singlePoleContactPair l m ^ 2 * I at hs
  obtain ⟨N, hn, hp⟩ := singlePole_price_numerator hi hnorm hs
  obtain ⟨he, hl', ht⟩ := P.actual_readings hlm hmv hv hx hgeom
    (fun j ↦ (hwidth j).symm) hh hi hU hnorm hs hp
  refine ⟨H, I, N, hh, hi, hn, hs, hp, he, hl', ht, ?_⟩
  obtain ⟨_, hI₁, hIc₁, hIc₂⟩ := singlePoleEarlyFromWidth_data (1 / 2) l m P.v U
  change I.eval 1 = _ at hI₁
  change I.coeff 1 = _ at hIc₁
  change I.coeff 2 = _ at hIc₂
  have hwidth₂ : U.coeff 2 = w 2 := hwidth 2
  have hwidth₃ : U.coeff 3 = w 3 := hwidth 3
  rw [hwidth₂, hwidth₃] at hIc₁
  rw [hwidth₃] at hIc₂
  have hmass := (midpointWidth_mass_balance w hw.2 (L := 1 - l) (M := 1 - m) (v := P.v)).mp
    (by
      unfold SinglePoleMotionParameters.balance SinglePoleMotionParameters.B
        SinglePoleMotionParameters.C SinglePoleMotionParameters.D at hbal
      change (2 * (1 / (1 - l) + 1 / (1 - m)) - 1 - (w 1 + 2 * w 2 + 3 * w 3)) *
          (1 - 1 / 2) * (1 - P.v) + (1 - ((1 - l) * (1 - m)) ^ 2 * w 3) *
          (1 / 2 + P.v) + ((1 - l) * (1 - m)) ^ 2 *
          (w 2 + (2 * (l + m) + 2) * w 3) - 2 = 0 at hbal
      linear_combination hbal)
  have hIE : I.eval 1 = (1 - P.v) / (2 * ((1 - l) * (1 - m)) ^ 2) := by
    rw [hI₁]
    have hL := (sub_pos.mpr (hlm.trans (hmv.trans hv))).ne'
    have hM := (sub_pos.mpr (hmv.trans hv)).ne'
    field_simp [hL, hM] <;> ring
  exact midpoint_late_value_pos w hl hlm hmv hv hi hw.2 hw.1 hIE hIc₁ hIc₂ hmass hs

end SPR.N7
