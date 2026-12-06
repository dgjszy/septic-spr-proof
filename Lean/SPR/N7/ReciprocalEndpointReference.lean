import SPR.N7.EndpointReferenceSpectra

/-!
# Reciprocal sextic reference charts

For an origin certificate, reversing the degree-seven weak polynomial
removes its origin factor. The sextic core reverses through its own
degree, preserving parity and reversing the order within each root array.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Degree-six reflection preserves parity. -/
theorem axes_reflect_six {p : ℝ[X]} (hp : p.natDegree ≤ 6) :
    evenAxis (p.reflect 6) = -(evenAxis p).reflect 3 ∧
      oddAxis (p.reflect 6) = (oddAxis p).reflect 2 := by
  have hdeg : (p.reflect 6).natDegree ≤ 6 :=
    natDegree_reflect_le.trans (max_le le_rfl hp)
  constructor
  · ext j
    by_cases hj : j < 4
    · interval_cases j <;> norm_num [coeff_evenAxis, coeff_reflect, revAt]
    · rw [coeff_eq_zero_of_natDegree_lt ((evenAxis_degree_le hdeg).trans_lt (by omega)),
        coeff_neg, coeff_reflect, revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt ((evenAxis_degree_le hp).trans_lt (by omega)), neg_zero]
  · ext j
    by_cases hj : j < 3
    · interval_cases j <;> norm_num [coeff_oddAxis, coeff_reflect, revAt]
    · rw [coeff_eq_zero_of_natDegree_lt ((oddAxis_degree_le hdeg).trans_lt (by omega)),
        coeff_reflect, revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt ((oddAxis_degree_le hp).trans_lt (by omega))]

private theorem reflect_quadratic_factors {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((C x - X) * (C y - X)).reflect 2 =
      C (x * y) * ((C y⁻¹ - X) * (C x⁻¹ - X)) := by
  have hd (z : ℝ) : (C z - X).natDegree ≤ 1 := by compute_degree <;> norm_num
  have hflip (z : ℝ) (hz : z ≠ 0) : (C z - X).reflect 1 = -(C z * (C z⁻¹ - X)) := by
    have h : (C z - X).reflect 1 = (C z).reflect 1 - X.reflect 1 := by
      ext i
      simp only [coeff_reflect, coeff_sub]
    rw [h, mul_sub, ← C_mul, mul_inv_cancel₀ hz, map_one]
    simp
  rw [show (2 : ℕ) = 1 + 1 by decide, reflect_mul _ _ (hd x) (hd y), hflip x hx, hflip y hy, C_mul]
  ring

/-- Positive scales and exact root factors of the reflected sextic. -/
theorem sextic_reflected_axes_as_factors {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 6)
    (hs : IsHurwitz p) :
    let R := axisRoots (by decide) hm hd hs
    let s := R.even 0 * R.even 1 * R.even 2
    let r := p.coeff 5 * (R.odd 0 * R.odd 1)
    0 < s ∧ 0 < r ∧
      evenAxis (p.reflect 6) = C s * sourceTriple (R.even 2)⁻¹ (R.even 1)⁻¹ (R.even 0)⁻¹ ∧
      oddAxis (p.reflect 6) = C r * ((C (R.odd 1)⁻¹ - X) * (C (R.odd 0)⁻¹ - X)) := by
  let R := axisRoots (by decide) hm hd hs
  obtain ⟨h₅, hE, hO⟩ := sextic_axes_as_factors hm hd hs
  obtain ⟨he, ho⟩ := axes_reflect_six hd.le
  refine ⟨mul_pos (mul_pos (R.even_pos 0) (R.even_pos 1)) (R.even_pos 2),
    mul_pos h₅ (mul_pos (R.odd_pos 0) (R.odd_pos 1)), ?_, ?_⟩
  · rw [he, hE]
    exact neg_reflect_sourceTriple (R.even_pos 0).ne' (R.even_pos 1).ne' (R.even_pos 2).ne'
  · rw [ho, hO, reflect_C_mul, reflect_quadratic_factors (R.odd_pos 0).ne' (R.odd_pos 1).ne',
      ← mul_assoc, ← C_mul]

/-- The unnormalized reflected sextic has an interlacing chart with the
even and odd arrays reversed separately. -/
def sexticReflectedAxisRoots {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 6)
    (hs : IsHurwitz p) : AxisRoots 6 (p.reflect 6) := by
  let R := axisRoots (by decide) hm hd hs
  let e (i : Fin 3) := (R.even i.rev)⁻¹
  let o (j : Fin 2) := (R.odd j.rev)⁻¹
  have he (i : Fin 3) : 0 < e i := inv_pos.mpr (R.even_pos i.rev)
  have ho (j : Fin 2) : 0 < o j := inv_pos.mpr (R.odd_pos j.rev)
  refine ⟨e, o, he, ho, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (inv_lt_inv₀ (R.even_pos i.rev) (R.even_pos j.rev)).mpr
      (R.even_order (by simpa using hij))
  · intro i j hij
    exact (inv_lt_inv₀ (R.odd_pos i.rev) (R.odd_pos j.rev)).mpr
      (R.odd_order (by simpa using hij))
  · intro i j hij
    apply (inv_lt_inv₀ (R.even_pos i.rev) (R.odd_pos j.rev)).mpr
    apply R.odd_before_even
    simp only [Fin.val_rev]
    omega
  · intro j i hji
    apply (inv_lt_inv₀ (R.odd_pos j.rev) (R.even_pos i.rev)).mpr
    apply R.even_before_odd
    simp only [Fin.val_rev]
    omega
  · obtain ⟨_, _, hE, _⟩ := sextic_reflected_axes_as_factors hm hd hs
    change evenAxis (p.reflect 6) = C (R.even 0 * R.even 1 * R.even 2) *
      sourceTriple (e 0) (e 1) (e 2) at hE
    rw [hE, leadingCoeff_mul, leadingCoeff_C]
    conv_lhs => rw [sourceTriple_factors, ← mul_assoc, ← C_mul]
    congr 1
  · obtain ⟨_, _, _, hO⟩ := sextic_reflected_axes_as_factors hm hd hs
    let r := p.coeff 5 * (R.odd 0 * R.odd 1)
    have hfac : oddAxis (p.reflect 6) = C r * nodeProduct o := by
      rw [hO, nodeProduct, Fin.prod_univ_two]
      change C r * ((C (o 0) - X) * (C (o 1) - X)) =
        C r * ((X - C (o 0)) * (X - C (o 1)))
      ring
    rw [hfac, leadingCoeff_mul, leadingCoeff_C, (nodeProduct_monic o).leadingCoeff, mul_one]
    rfl

/-- The reciprocal of a sample in sextic cell `r` has even-root order
corresponding to cell `5 - r`. -/
theorem sextic_reflected_even_root_cell {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 6)
    (hs : IsHurwitz p) {r : ℕ} (hr : r ≤ 5) {w : ℝ} (hw : 0 < w)
    (hc : InPhaseCell r (rootPhase p w)) (j : Fin 3) :
    let R := sexticReflectedAxisRoots hm hd hs
    (2 * j.val + 1 ≤ 5 - r → R.even j < (w ^ 2)⁻¹) ∧
      (5 - r < 2 * j.val + 1 → (w ^ 2)⁻¹ < R.even j) := by
  let R := axisRoots (by decide) hm hd hs
  have hj := j.isLt
  have hrev : j.rev.val = 2 - j.val := by simp [Fin.val_rev]
  have hx := sq_pos_of_pos hw
  have he := sextic_even_root_cell hm hd hs j.rev hw hc
  constructor <;> intro h
  · exact (inv_lt_inv₀ (R.even_pos j.rev) hx).mpr (he.2 (by omega))
  · exact (inv_lt_inv₀ hx (R.even_pos j.rev)).mpr (he.1 (by omega))

/-- The same reciprocal sample has the odd-root order of cell `5 - r`. -/
theorem sextic_reflected_odd_root_cell {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 6)
    (hs : IsHurwitz p) {r : ℕ} (hr : r ≤ 5) {w : ℝ} (hw : 0 < w)
    (hc : InPhaseCell r (rootPhase p w)) (j : Fin 2) :
    let R := sexticReflectedAxisRoots hm hd hs
    (2 * j.val + 2 ≤ 5 - r → R.odd j < (w ^ 2)⁻¹) ∧
      (5 - r < 2 * j.val + 2 → (w ^ 2)⁻¹ < R.odd j) := by
  let R := axisRoots (by decide) hm hd hs
  have hj := j.isLt
  have hrev : j.rev.val = 1 - j.val := by simp [Fin.val_rev]
  have hx := sq_pos_of_pos hw
  have ho := sextic_odd_root_cell hm hd hs j.rev hw hc
  constructor <;> intro h
  · exact (inv_lt_inv₀ (R.odd_pos j.rev) hx).mpr (ho.2 (by omega))
  · exact (inv_lt_inv₀ hx (R.odd_pos j.rev)).mpr (ho.1 (by omega))

end

end SPR.N7
