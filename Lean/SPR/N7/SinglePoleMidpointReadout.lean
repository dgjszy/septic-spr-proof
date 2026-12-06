import SPR.N7.SinglePoleMidpointCompact
import SPR.N7.SinglePoleReconstruction

/-!
# The midpoint coefficient readout has the exact spectral identity

The finite width vector is converted to the ordinary real
polynomial. The fixed contact sum, product and gap identify the
explicit continuity formulas with the exact spectral residuals.
-/

namespace SPR.N7

open Polynomial

/-- A width vector in the ordinary power basis. -/
noncomputable def midpointWidthPolynomial (w : Fin 4 → ℝ) : ℝ[X] :=
  C (w 0) + C (w 1) * X + C (w 2) * X ^ 2 + C (w 3) * X ^ 3

/-- Each width coordinate is the corresponding ordinary coefficient. -/
theorem midpointWidthPolynomial_coeff (w : Fin 4 → ℝ) (i : Fin 4) :
    (midpointWidthPolynomial w).coeff i.val = w i := by
  fin_cases i <;> simp [midpointWidthPolynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]

/-- The degree bound includes the vanishing of any monomial. -/
theorem midpointWidthPolynomial_degree (w : Fin 4 → ℝ) :
    (midpointWidthPolynomial w).natDegree ≤ 3 := by
  unfold midpointWidthPolynomial
  compute_degree

/-- Unit total mass equals the value of the ordinary width at one. -/
theorem midpointWidthPolynomial_at_one (w : Fin 4 → ℝ) (h : w ∈ stdSimplex ℝ (Fin 4)) :
    (midpointWidthPolynomial w).eval 1 = 1 := by
  have he := h.2
  rw [Fin.sum_univ_four] at he
  simpa [midpointWidthPolynomial, add_assoc] using he

/-- The contact product and sum determine their exact polynomial,
with the same constant gap at the surviving contact. -/
theorem singlePoleContactFamily_powers {τ v q l m : ℝ}
    (h : ∀ t, singlePoleContactFamily τ v q t = (t - l) * (t - m)) :
    l * m = v * τ + q ∧ l + m = v + τ + q ∧ (1 - l) * (1 - m) = (1 - v) * (1 - τ) := by
  have h0 := h 0
  have h1 := h 1
  simp only [singlePoleContactFamily, sub_zero, sub_self, zero_mul, add_zero, zero_add,
    zero_sub, one_mul] at h0 h1
  exact ⟨by nlinarith only [h0], by nlinarith only [h0, h1], h1.symm⟩

/-- The compatibility for the midpoint family is the single-pole
moment balance with the same actual contact roots. -/
theorem MidpointMotionContext.balance_iff_compatibility (P : MidpointMotionContext)
    {z l m : ℝ} {w : Fin 4 → ℝ} (hl : 0 < l) (hlm : l < m) (hm : m < 1)
    (hgeom : ∀ t, singlePoleContactFamily P.τ P.v z t = (t - l) * (t - m))
    (hw : w ∈ stdSimplex ℝ (Fin 4)) :
    let Q : SinglePoleMotionParameters :=
      ⟨l, m, hl, hlm, hm, w 0, w 1, w 2, w 3, hw.1 0, hw.1 1, hw.1 2, hw.1 3,
        Fin.sum_univ_four w ▸ hw.2⟩
    P.compatibility z w = 0 ↔ Q.balance (1 / 2) P.v = 0 := by
  let Q : SinglePoleMotionParameters :=
    ⟨l, m, hl, hlm, hm, w 0, w 1, w 2, w 3, hw.1 0, hw.1 1, hw.1 2, hw.1 3,
      Fin.sum_univ_four w ▸ hw.2⟩
  let L := 1 - l
  let M := 1 - m
  let a := L * M
  let s := l + m
  obtain ⟨_, hsum, hprod⟩ := singlePoleContactFamily_powers hgeom
  have hL : 0 < L := sub_pos.mpr (hlm.trans hm)
  have hM : 0 < M := sub_pos.mpr hm
  have hea : P.contactGap = a := hprod.symm
  have hes : P.contactSum z = s := hsum.symm
  change P.compatibility z w = 0 ↔ Q.balance (1 / 2) P.v = 0
  unfold compatibility earlyCoefficients
  rw [hea, hes]
  dsimp only
  have hE : 2 * a * (2 - s) * ((1 - P.v) / (2 * a ^ 2)) =
      (1 / L + 1 / M) * (1 - P.v) := by
    unfold a s L M
    field_simp [show 1 - l ≠ 0 from hL.ne', show 1 - m ≠ 0 from hM.ne']
    ring
  rw [hE]
  unfold SinglePoleMotionParameters.balance SinglePoleMotionParameters.D
    SinglePoleMotionParameters.C SinglePoleMotionParameters.B
  change _ ↔ (2 * (1 / L + 1 / M) - 1 - (w 1 + 2 * w 2 + 3 * w 3)) *
      (1 - 1 / 2) * (1 - P.v) + (1 - a ^ 2 * w 3) * (1 / 2 + P.v) +
      a ^ 2 * (w 2 + (2 * s + 2) * w 3) - 2 = 0
  constructor <;> intro hc <;> linear_combination hc

end SPR.N7
