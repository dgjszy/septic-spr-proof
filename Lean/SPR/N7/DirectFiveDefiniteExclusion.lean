import SPR.N7.DirectFiveWidthGate

/-!
# Exclusion of the definite five-contact terminal

The reflected sheet gives the same contact factor at each pole.
The two last normalized charges then coincide with the decreasing
head-residue model, contradicting their strict order.
-/

namespace SPR.N7.DirectFiveGeometry.DefiniteChart

open Polynomial SPR.General.RadiusBound

variable (E : DefiniteChart)

/-- The reflected sheet recovers the contact factor at a reference
pole, with the other two pole factors explicit. -/
theorem contact_product_at_pole {s d : ℝ}
    (hP : fiveContactPolynomial E.u E.v E.w E.a E.b =
      C (-2) * nodeProduct E.parameter * (X ^ 2 + C s * X + C d))
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (E.pole i - E.a) * (E.pole i - E.b) =
      (1 + E.parameter i * E.parameter j) * (1 + E.parameter i * E.parameter k) /
        E.parameter i ^ 2 * reciprocalCofactor s d (E.parameter i) := by
  let q := E.parameter i
  let A := (E.pole i - E.a) * (E.pole i - E.b)
  let Q := reciprocalCofactor s d q
  have hq : 0 < q := positiveHeadParameter_pos _
  obtain ⟨hx, hy⟩ := direct_contact_sheet_values hP hq.ne'
  rw [show headCoordinate q = E.pole i from E.coordinate_parameter i] at hx hy
  have hprod0 : (q - E.parameter 0) * (q - E.parameter 1) * (q - E.parameter 2) = 0 := by
    fin_cases i <;> simp [q]
  rw [hprod0, mul_zero, zero_mul, zero_div] at hx
  have hprod : (1 + q * E.parameter 0) * (1 + q * E.parameter 1) * (1 + q * E.parameter 2) =
      (1 + q * q) * (1 + q * E.parameter j) * (1 + q * E.parameter k) := by
    have h0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
    have h1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
    have h2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact (hij rfl).elim
      | exact (hik rfl).elim
      | exact (hjk rfl).elim
      | unfold q; simp only [h0, h1, h2] <;> ac_rfl
  rw [hprod] at hy
  change (sourceTriple E.u E.v E.w).eval (E.pole i) - A * (q + q⁻¹) = 0 at hx
  change (sourceTriple E.u E.v E.w).eval (E.pole i) + A * (q + q⁻¹) =
    2 * ((1 + q * q) * (1 + q * E.parameter j) * (1 + q * E.parameter k)) * Q / q ^ 3 at hy
  have hm : 0 < q + q⁻¹ := add_pos hq (inv_pos.mpr hq)
  have hshape : q + q⁻¹ = (1 + q * q) / q := by
    field_simp [hq.ne'] <;> ring
  have he : (2 * (q + q⁻¹)) * A =
      (2 * (q + q⁻¹)) * ((1 + q * E.parameter j) * (1 + q * E.parameter k) / q ^ 2 * Q) := by
    calc
      _ = 2 * ((1 + q * q) * (1 + q * E.parameter j) * (1 + q * E.parameter k)) * Q / q ^ 3 := by
        linear_combination hy - hx
      _ = _ := by
        rw [hshape]
        field_simp [hq.ne']
  exact mul_left_cancel₀ (mul_pos (by norm_num) hm).ne' he

/-- The strict late head charge of a definite normalized chart is
incompatible with its actual reciprocal factors. -/
theorem impossible (E : DefiniteChart) : False := by
  obtain ⟨s, d, hP, hW⟩ := E.cofactor_exists
  obtain ⟨hd, _, hs, hgate, hv⟩ := E.width_gate hP hW
  let q₁ := E.parameter 0
  let q₂ := E.parameter 1
  let q₃ := E.parameter 2
  let D := sourceTriple E.c₁ E.c₂ E.c₃
  let A := (X - C E.a) * (X - C E.b)
  let g := E.c₃ - E.c₂
  have hq₁ : 0 < q₁ := positiveHeadParameter_pos _
  have h₁₂ : q₁ < q₂ := E.parameter_strictMono (by decide)
  have h₂₃ : q₂ < q₃ := E.parameter_strictMono (by decide)
  have hq₂ := hq₁.trans h₁₂
  have hq₃ := hq₂.trans h₂₃
  have hc₁₂ := E.first_u.trans (E.u_v.trans E.v_second)
  have hc₂₃ := E.second_a.trans (E.a_b.trans E.b_third)
  have hvc₃ := E.v_second.trans hc₂₃
  have hoc₂ := E.origin_first.trans hc₁₂
  have hoc₃ := hoc₂.trans hc₂₃
  have hg : 0 < g := sub_pos.mpr hc₂₃
  have ht₁ : headCoordinate q₁ = E.c₁ := E.coordinate_parameter 0
  have ht₂ : headCoordinate q₂ = E.c₂ := E.coordinate_parameter 1
  have ht₃ : headCoordinate q₃ = E.c₃ := E.coordinate_parameter 2
  have hA₂ : A.eval E.c₂ =
      (1 + q₂ * q₁) * (1 + q₂ * q₃) / q₂ ^ 2 * reciprocalCofactor s d q₂ := by
    simp only [A, eval_mul, eval_sub, eval_X, eval_C]
    exact E.contact_product_at_pole hP 1 0 2 (by decide) (by decide) (by decide)
  have hA₃ : A.eval E.c₃ =
      (1 + q₃ * q₁) * (1 + q₃ * q₂) / q₃ ^ 2 * reciprocalCofactor s d q₃ := by
    simp only [A, eval_mul, eval_sub, eval_X, eval_C]
    exact E.contact_product_at_pole hP 2 0 1 (by decide) (by decide) (by decide)
  have hD₂ : D.derivative.eval E.c₂ = (E.c₂ - E.c₁) * g := by
    rw [show D = sourceTriple _ _ _ by rfl, ReducedChart.sourceTriple_derivative_eval]
    unfold g
    ring
  have hD₃ : D.derivative.eval E.c₃ = -(E.c₃ - E.c₁) * g := by
    rw [show D = sourceTriple _ _ _ by rfl, ReducedChart.sourceTriple_derivative_eval]
    unfold g
    ring
  have hφ {q : ℝ} (hq : 0 < q) : (headCoordinate q) ^ 2 + 4 = (q + q⁻¹) ^ 2 := by
    rw [show q + q⁻¹ = headMagnitude q by rfl, headMagnitude_eq_sqrt hq,
      Real.sq_sqrt (by positivity)]
  have hR₂ : ReducedChart.normalizedHeadCharge D A E.v E.o E.c₂ =
      directHeadResidue q₁ E.v E.o d s g q₂ q₃ := by
    unfold ReducedChart.normalizedHeadCharge directHeadResidue
    rw [hA₂, hD₂, ← hφ hq₂, ht₂, ht₁]
    unfold reciprocalCofactor
    field_simp [hq₂.ne', hg.ne', sub_ne_zero.mpr hc₁₂.ne.symm,
      sub_ne_zero.mpr E.v_second.ne, sub_ne_zero.mpr E.v_second.ne.symm,
      sub_ne_zero.mpr hoc₂.ne.symm]
    ring
  have hR₃ : -ReducedChart.normalizedHeadCharge D A E.v E.o E.c₃ =
      directHeadResidue q₁ E.v E.o d s g q₃ q₂ := by
    unfold ReducedChart.normalizedHeadCharge directHeadResidue
    rw [hA₃, hD₃, ← hφ hq₃, ht₃, ht₁]
    unfold reciprocalCofactor
    field_simp [hq₃.ne', hg.ne', sub_ne_zero.mpr (hc₁₂.trans hc₂₃).ne.symm,
      sub_ne_zero.mpr hvc₃.ne, sub_ne_zero.mpr hvc₃.ne.symm, sub_ne_zero.mpr hoc₃.ne.symm]
    ring
  have hcharge := E.late_charge
  change ReducedChart.normalizedHeadCharge D A E.v E.o E.c₂ <
    -ReducedChart.normalizedHeadCharge D A E.v E.o E.c₃ at hcharge
  rw [hR₂, hR₃] at hcharge
  have hv₂ : E.v < headCoordinate q₂ := by rw [ht₂]; exact E.v_second
  have hlt := directHeadResidue_strict_compare hq₁ h₁₂ h₂₃ hv hv₂ E.origin_neg hd hs hgate
  change directHeadResidue q₁ E.v E.o d s (headCoordinate q₃ - headCoordinate q₂) q₃ q₂ <
    directHeadResidue q₁ E.v E.o d s (headCoordinate q₃ - headCoordinate q₂) q₂ q₃ at hlt
  rw [ht₃, ht₂] at hlt
  exact hlt.not_gt hcharge

end SPR.N7.DirectFiveGeometry.DefiniteChart
