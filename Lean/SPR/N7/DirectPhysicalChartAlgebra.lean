import SPR.N7.DirectPhysicalWidthStationary
import SPR.N7.DirectFilledLateQuadratic

/-!
# The two common square-contact polynomials in the flat chart

The two sheets supply the sum and difference of the six actual
factors. These identities read the lower quadratic with the same
decreasing residual value at both actual late contacts.
-/

namespace SPR.N7

/-- The reference affine expression in the relative frequency. -/
noncomputable def directFlatR (S₁ S₃ t : ℝ) : ℝ := S₁ + S₃ - t

/-- The flat quadratic at zero residual tilt. -/
noncomputable def directFlatD₀ (S₁ S₂ t : ℝ) : ℝ := t ^ 2 - S₁ * t + 1 + S₂

/-- The two combinations giving the flat cubic numerator. -/
noncomputable def directFlatP₀ (S₁ S₂ S₃ t : ℝ) : ℝ :=
  -t * directFlatD₀ S₁ S₂ t + 2 * directFlatR S₁ S₃ t

noncomputable def directFlatC₀ (S₁ S₂ S₃ t : ℝ) : ℝ :=
  t * directFlatR S₁ S₃ t + 2 * directFlatD₀ S₁ S₂ t

/-- Adding and subtracting the two sheets produces the same reference
quadratic and cubic from the common residual reading. -/
theorem directFlat_sheet_identities {q : ℝ} (hq : q ≠ 0) (S₁ S₂ S₃ J G : ℝ) :
    let t := q - q⁻¹
    let U := directResidualU S₁ S₂ S₃ q * (q ^ 2 * (q + G) * J)
    let V := directResidualV S₁ S₂ S₃ q * ((1 - q * G) * J)
    U + V = q ^ 2 * (q ^ 2 + 1) * J * (directFlatD₀ S₁ S₂ t - G * directFlatR S₁ S₃ t) ∧
      -U + V = q ^ 3 * J * (directFlatP₀ S₁ S₂ S₃ t - G * directFlatC₀ S₁ S₂ S₃ t) := by
  dsimp only
  unfold directResidualU directResidualV directFlatP₀ directFlatC₀ directFlatD₀ directFlatR
  constructor <;> field_simp [hq] <;> ring

/-- The filled quadratic is the same lower expression evaluated
at a frozen residual reading. -/
theorem directFlat_filled {u v w g t : ℝ} :
    let S₁ := u + v + w
    let S₂ := u * v + v * w + u * w
    let S₃ := u * v * w
    directFlatD₀ S₁ S₂ t - g * directFlatR S₁ S₃ t = directFilledQuadratic u v w g t := by
  unfold directFlatD₀ directFlatR directFilledQuadratic
  ring

end SPR.N7
