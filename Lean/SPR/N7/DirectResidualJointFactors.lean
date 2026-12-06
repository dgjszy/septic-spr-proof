import SPR.N7.DirectResidualMonotonicity
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# One residual function from all three Cayley factors

The cubic elementary symmetric coefficients give the exact numerator
and denominator of the product on both sheets. Their positive readings
determine a single positive width factor and its stationary derivative
at the physical endpoint.
-/

namespace SPR.N7

/-- Numerator of the three true relative Cayley factors. -/
noncomputable def directResidualU (A₁ A₂ A₃ q : ℝ) : ℝ :=
  q ^ 3 - A₁ * q ^ 2 + A₂ * q - A₃

/-- Denominator of the same product. -/
noncomputable def directResidualV (A₁ A₂ A₃ q : ℝ) : ℝ :=
  1 + A₁ * q + A₂ * q ^ 2 + A₃ * q ^ 3

/-- The exact sum of the two cleared products gives the common affine factor. -/
theorem directResidualUV_sum (A₁ A₂ A₃ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    q * directResidualU A₁ A₂ A₃ q + q ^ 2 * directResidualV A₁ A₂ A₃ q =
      q ^ 2 * (q ^ 2 + 1) * directResidualJ A₂ A₃ (q - q⁻¹) := by
  unfold directResidualU directResidualV directResidualJ
  field_simp [hq]
  ring

/-- The positive sheet fixes the sign of the common affine factor. -/
theorem directResidualJ_pos_of_products {A₁ A₂ A₃ q : ℝ} (hq : 0 < q)
    (hU : 0 < directResidualU A₁ A₂ A₃ q) (hV : 0 < directResidualV A₁ A₂ A₃ q) :
    0 < directResidualJ A₂ A₃ (q - q⁻¹) := by
  have h := add_pos (mul_pos hq hU) (mul_pos (sq_pos_of_pos hq) hV)
  rw [directResidualUV_sum A₁ A₂ A₃ hq.ne'] at h
  exact pos_of_mul_pos_right h (by positivity)

set_option maxHeartbeats 1200000 in
/-- Both actual residual products read one common rational function. -/
theorem directResidualUV_readouts {A₁ A₂ A₃ q : ℝ} (hq : q ≠ 0)
    (hJ : directResidualJ A₂ A₃ (q - q⁻¹) ≠ 0) :
    let t := q - q⁻¹
    let J := directResidualJ A₂ A₃ t
    let g := directResidualG A₁ A₂ A₃ t
    directResidualU A₁ A₂ A₃ q = q ^ 2 * (q + g) * J ∧
      directResidualV A₁ A₂ A₃ q = (1 - q * g) * J := by
  dsimp only
  let t := q - q⁻¹
  let J := directResidualJ A₂ A₃ t
  let g := directResidualG A₁ A₂ A₃ t
  change directResidualU A₁ A₂ A₃ q = q ^ 2 * (q + g) * J ∧
    directResidualV A₁ A₂ A₃ q = (1 - q * g) * J
  have hG : g * J = -t * J + (t - A₁ - A₃) := by
    unfold g directResidualG
    rw [add_mul, show directResidualJ A₂ A₃ t = J from rfl, div_mul_cancel₀ _ hJ]
  constructor
  · calc
      directResidualU A₁ A₂ A₃ q = q ^ 2 * (q * J + (-t * J + (t - A₁ - A₃))) := by
        unfold directResidualU J directResidualJ t
        field_simp [hq]
        ring
      _ = q ^ 2 * (q + g) * J := by rw [← hG]; ring
  · calc
      directResidualV A₁ A₂ A₃ q = J - q * (-t * J + (t - A₁ - A₃)) := by
        unfold directResidualV J directResidualJ t
        field_simp [hq]
        ring
      _ = (1 - q * g) * J := by rw [← hG]; ring

/-- The physical width factor is positive when both sheet products are positive. -/
theorem directResidual_widthFactor_pos {A₁ A₂ A₃ q : ℝ} (hq : 0 < q)
    (hU : 0 < directResidualU A₁ A₂ A₃ q) (hV : 0 < directResidualV A₁ A₂ A₃ q) :
    let t := q - q⁻¹
    let g := directResidualG A₁ A₂ A₃ t
    0 < 1 - t * g - g ^ 2 := by
  let t := q - q⁻¹
  let g := directResidualG A₁ A₂ A₃ t
  have hJ := directResidualJ_pos_of_products hq hU hV
  obtain ⟨h₁, h₂⟩ := directResidualUV_readouts hq.ne' hJ.ne'
  change 0 < 1 - t * g - g ^ 2
  have hu : 0 < q + g := by
    rw [h₁] at hU
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hU hJ.le) (sq_nonneg q)
  have hv : 0 < 1 - q * g := by
    rw [h₂] at hV
    exact pos_of_mul_pos_left hV hJ.le
  have h := mul_pos hu hv
  have he : (q + g) * (1 - q * g) = q * (1 - t * g - g ^ 2) := by
    unfold t
    field_simp [hq.ne']
    ring
  rw [he] at h
  exact pos_of_mul_pos_right h hq.le

/-- The strict ordinary residual product makes the endpoint value
of the same common residual function strictly positive. -/
theorem directResidual_endpointG_pos {A₁ A₂ A₃ h m : ℝ} (hh : 0 < h) (hm : 0 < m)
    (hprod : m < h ^ 3)
    (hU : 0 < directResidualU A₁ A₂ A₃ h⁻¹)
    (hV : 0 < directResidualV A₁ A₂ A₃ h⁻¹)
    (he : m * directResidualU A₁ A₂ A₃ h⁻¹ = directResidualV A₁ A₂ A₃ h⁻¹) :
    0 < directResidualG A₁ A₂ A₃ (h⁻¹ - h) := by
  let q := h⁻¹
  have hq : 0 < q := inv_pos.mpr hh
  let T := q - q⁻¹
  let J := directResidualJ A₂ A₃ T
  let g := directResidualG A₁ A₂ A₃ T
  have hJ : 0 < J := directResidualJ_pos_of_products hq hU hV
  obtain ⟨h₁, h₂⟩ := directResidualUV_readouts hq.ne' hJ.ne'
  change m * directResidualU A₁ A₂ A₃ q = directResidualV A₁ A₂ A₃ q at he
  rw [h₁, h₂] at he
  have hc : m * q ^ 2 * (q + g) = 1 - q * g := by
    apply mul_right_cancel₀ hJ.ne'
    simpa only [mul_assoc] using he
  have hg : (q + m * q ^ 2) * g = 1 - m * q ^ 3 := by
    linear_combination hc
  have hp : m * q ^ 3 < 1 := by
    change m * (h⁻¹) ^ 3 < 1
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_lt_one (pow_pos hh 3)).mpr hprod
  have hpos₀ : 0 < (q + m * q ^ 2) * g := by
    rw [hg]
    exact sub_pos.mpr hp
  have hpos : 0 < g := pos_of_mul_pos_right hpos₀
    (add_nonneg hq.le (mul_nonneg hm.le (sq_nonneg q))) 
  simpa only [g, T, q, inv_inv] using hpos

end SPR.N7
