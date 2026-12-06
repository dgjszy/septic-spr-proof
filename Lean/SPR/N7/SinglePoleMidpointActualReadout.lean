import SPR.N7.SinglePoleMidpointReadout
import SPR.N7.SinglePoleSpectralCoefficients

/-!
# Matching a polynomial spectrum with the midpoint compact data

The genuine ordinary coefficients determine the same early and
late residuals used by the compact family. Its negative test
value is the exact polynomial price numerator.
-/

namespace SPR.N7

open Polynomial

/-- A compatible spectrum and its actual coefficient vector have
the explicit midpoint readings used for the compact minimization. -/
theorem MidpointMotionContext.actual_readings (P : MidpointMotionContext)
    {l m z : ℝ} {H I U N : ℝ[X]} {w : Fin 4 → ℝ}
    (hlm : l < m) (hm : m < P.v) (hv : P.v < 1) (hx : P.x < 1)
    (hgeom : ∀ t, singlePoleContactFamily P.τ P.v z t = (t - l) * (t - m))
    (hw : ∀ i : Fin 4, w i = U.coeff i.val)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hnorm : U.eval 1 = 1)
    (hS : (1 - X) ^ 2 * H + singlePoleReference (1 / 2) P.v * U =
      singlePoleContactPair l m ^ 2 * I)
    (hP : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I) - singlePoleReference (1 / 2) P.v *
        singlePoleAffine (a * I.coeff 2) = (1 - X) * N) :
    (∀ t, P.earlyRead z w t = I.eval t) ∧
      (∀ t, P.lateRead z w t = H.eval t) ∧ P.testRead z w = N.eval P.x := by
  obtain ⟨hprod, hsum, hgap⟩ := singlePoleContactFamily_powers hgeom
  have hsum' : P.contactSum z = l + m := hsum.symm
  have hprod' : P.contactProduct z = l * m := hprod.symm
  have hgap' : P.contactGap = (1 - l) * (1 - m) := hgap.symm
  have ha : 0 < P.contactGap := by
    rw [hgap']
    exact mul_pos (sub_pos.mpr (hlm.trans (hm.trans hv))) (sub_pos.mpr (hm.trans hv))
  have hwidth₀ : w 0 = U.coeff 0 := hw 0
  have hwidth₁ : w 1 = U.coeff 1 := hw 1
  have hwidth₂ : w 2 = U.coeff 2 := hw 2
  have hwidth₃ : w 3 = U.coeff 3 := hw 3
  obtain ⟨hi₂, hi₁⟩ := singlePole_residual_high_coefficients hH hI hU hS
  have hi₀ : I.coeff 0 = (1 - P.v) / (2 * P.contactGap ^ 2) - I.coeff 1 - I.coeff 2 := by
    have he := congrArg (eval (1 : ℝ)) hS
    simp only [singlePoleReference, singlePoleContactPair, eval_add, eval_mul, eval_pow,
      eval_sub, eval_one, eval_X, eval_C, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul,
      zero_add, one_mul, hnorm, mul_one] at he
    rw [← hgap'] at he
    have hvI : I.eval 1 = (1 - P.v) / (2 * P.contactGap ^ 2) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ ha.ne'))).mpr
      linarith only [he]
    rw [motionQuadratic_eval hI] at hvI
    norm_num at hvI
    linarith only [hvI]
  have hu : P.earlyCoefficients z w = (I.coeff 0, I.coeff 1, I.coeff 2) := by
    unfold earlyCoefficients
    rw [hsum', hwidth₂, hwidth₃, ← hi₂]
    dsimp only
    have hV : U.coeff 2 + (2 * (l + m) - (1 / 2 + P.v)) * I.coeff 2 = I.coeff 1 := by
      rw [hi₁, hi₂]
      ring
    rw [hV, hi₀]
  have heval (t : ℝ) : P.earlyRead z w t = I.eval t := by
    unfold earlyRead
    rw [hu, motionQuadratic_eval hI]
    ring
  obtain ⟨hh₀, hh₂, hh₁⟩ := singlePole_spectral_lower_readout hH hI hS
  have hh : P.lateCoefficients z w = (H.coeff 0, H.coeff 1, H.coeff 2) := by
    unfold lateCoefficients
    rw [hu, hsum', hprod', hwidth₀, hwidth₁, hwidth₂, hwidth₃]
    dsimp only
    rw [hh₀]
    have hH₂ : I.coeff 0 - 2 * (l + m) * I.coeff 1 + ((l + m) ^ 2 + 2 * (l * m)) *
        I.coeff 2 - (U.coeff 1 - (1 / 2 + P.v) * U.coeff 2 + P.v / 2 * U.coeff 3) =
          H.coeff 2 := by
      rw [hh₂]
      ring
    rw [hH₂, hh₁]
    congr 1 <;> congr 1 <;> ring
  have hevalH (t : ℝ) : P.lateRead z w t = H.eval t := by
    unfold lateRead
    rw [hh, motionQuadratic_eval hH]
    ring
  refine ⟨heval, hevalH, ?_⟩
  have he := congrArg (eval P.x) hP
  simp only [singlePoleReference, singlePoleContactPair, singlePoleAffine, eval_sub, eval_mul,
    eval_add, eval_C, eval_X, eval_one] at he
  unfold testRead
  dsimp only
  rw [hgeom, heval, hwidth₃, ← hi₂, hgap']
  apply (div_eq_iff (sub_pos.mpr hx).ne').mpr
  linarith only [he]

end SPR.N7
