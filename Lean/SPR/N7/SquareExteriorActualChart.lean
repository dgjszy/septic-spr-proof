import SPR.N7.SquareExteriorBudgetReadings
import SPR.N7.SquarePriceFaceChart

/-!
# Identifying the exact exterior path with an actual normalized chart

The same three contact values fix both quadratics. The common
division of the exterior factor and the contact polynomial
fixes every original width coefficient with a positive factor.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

/-- Recover all three fixed prices from the same finite chart. -/
noncomputable def SquarePriceFaceChart.exteriorPrices (F : SquarePriceFaceChart) :
    SquareExteriorPrices where
  t := F.t
  P := (F.p ^ 2)⁻¹
  Q := F.q ^ 2
  t_pos := F.t_pos
  t_lt_one := F.t_lt_one
  P_gt_one := by
    rw [← one_div]
    apply (one_lt_div (sq_pos_of_pos F.p_pos)).mpr
    simpa only [one_pow] using (sq_lt_sq₀ F.p_pos.le zero_le_one).mpr F.p_lt_one
  Q_pos := sq_pos_of_pos F.q_pos
  Q_lt_one := by
    simpa only [one_pow] using (sq_lt_sq₀ F.q_pos.le zero_le_one).mpr F.q_lt_one

private theorem squareExterior_quadratic_ext {A : SquareExteriorPrices} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2)
    (he : ∀ i, P.eval (A.nodes i) = Q.eval (A.nodes i)) : P = Q := by
  rw [threePole_interpolation A.nodes_order.injective hP,
    threePole_interpolation A.nodes_order.injective hQ]
  apply Finset.sum_congr rfl
  intro i _
  rw [he i]

/-- The initial exterior-path width is the same actual ordinary
width after division by the square of the exterior position. -/
theorem SquarePriceFaceChart.exterior_initial (F : SquarePriceFaceChart) :
    let A := F.exteriorPrices
    let r := F.e⁻¹
    let x := F.x
    r ∈ Ioc 0 1 ∧ r < 1 ∧
      A.contact r = C r * F.G ∧ A.lower x = F.H ∧ A.early x = F.I ∧
      A.width r x = C (r ^ 2) * F.U := by
  let A := F.exteriorPrices
  let r := F.e⁻¹
  let x := F.x
  have he := zero_lt_one.trans F.e_gt_one
  have hr : 0 < r := inv_pos.mpr he
  have hr₁ : r < 1 := (inv_lt_one₀ he).mpr F.e_gt_one
  have hre : r * F.e = 1 := inv_mul_cancel₀ he.ne'
  have hP : A.P = (F.p ^ 2)⁻¹ := rfl
  have hQ : A.Q = F.q ^ 2 := rfl
  have ht : 0 < 1 - F.t := sub_pos.mpr F.t_lt_one
  have hH : A.lower x = F.H := by
    apply Polynomial.funext
    intro s
    rw [F.H_eval]
    change eval s ((C (1 + F.t * x / (1 - F.t)) * X - C (F.t * x / (1 - F.t))) ^ 2) = _
    simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X]
    have hbase : (1 + F.t * x / (1 - F.t)) * s - F.t * x / (1 - F.t) =
        -((1 - s) * x / ((1 - F.t) / F.t) - s) := by
      field_simp [F.t_pos.ne', ht.ne']
      ring
    rw [hbase, neg_sq]
  have hG : A.contact r = C r * F.G := by
    apply squareExterior_quadratic_ext (A := A)
    · unfold SquareExteriorPrices.contact
      compute_degree
    · exact (natDegree_C_mul_le _ _).trans F.G_degree
    intro i
    rw [A.contact_vals, eval_mul, eval_C]
    simp only [SquareExteriorPrices.exterior, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    fin_cases i
    · change (1 - r * 0) * A.P = r * F.G.eval 0
      rw [F.G_zero, hP, div_eq_mul_inv, ← mul_assoc, hre]
      simp
    · change (1 - r * F.t) * A.Q = r * F.G.eval F.t
      rw [F.G_first, hQ]
      linear_combination -(F.q ^ 2) * hre
    · change (1 - r * 1) * 1 = r * F.G.eval 1
      rw [F.G_last]
      linear_combination -hre
  have hI : A.early x = F.I := by
    apply squareExterior_quadratic_ext (A := A)
    · unfold SquareExteriorPrices.early
      compute_degree
    · exact F.I_degree
    intro i
    rw [A.early_matches_lower, hH]
    fin_cases i
    · change F.H.eval 0 / A.P ^ 2 = F.I.eval 0
      rw [F.H_eval, F.I_zero, hP]
      field_simp [F.t_pos.ne', ht.ne', F.p_pos.ne']
      ring
    · change F.H.eval F.t / A.Q ^ 2 = F.I.eval F.t
      rw [F.H_eval, F.I_first, hQ]
      field_simp [F.t_pos.ne', ht.ne', F.q_pos.ne']
      ring
    · change F.H.eval 1 / (1 : ℝ) ^ 2 = F.I.eval 1
      rw [F.H_eval, F.I_last]
      have hd : (1 - F.t) / F.t ≠ 0 := (div_pos ht F.t_pos).ne'
      simp [hd]
  have hE : A.exterior r = C r * (C F.e - X) := by
    unfold SquareExteriorPrices.exterior
    rw [mul_sub, ← map_mul, hre, map_one]
  have hW : A.width r x = C (r ^ 2) * F.U := by
    have hnew := A.width_spectrum hr₁.le x
    rw [hG, hH, hI, hE, mul_pow, mul_pow, ← map_pow, mul_assoc, mul_assoc] at hnew
    have hold := congrArg (fun P : ℝ[X] ↦ C (r ^ 2) * P) F.spectrum
    change C (r ^ 2) * ((C F.e - X) ^ 2 * F.H + singlePoleReference F.t 1 * F.U) =
      C (r ^ 2) * (F.G ^ 2 * F.I) at hold
    rw [mul_add] at hold
    have hdiff : singlePoleReference F.t 1 * (A.width r x - C (r ^ 2) * F.U) = 0 := by
      change _ + singlePoleReference F.t 1 * A.width r x = _ at hnew
      rw [mul_sub]
      linear_combination hnew - hold
    have hT : singlePoleReference F.t 1 ≠ 0 := by
      rw [show F.t = A.t from rfl, ← A.nodeProduct_eq]
      exact (nodeProduct_monic A.nodes).ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hT)
  exact ⟨⟨hr, hr₁.le⟩, hr₁, hG, hH, hI, hW⟩

end SPR.N7
