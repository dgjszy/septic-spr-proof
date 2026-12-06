import SPR.N7.SquareExteriorActualChart
import SPR.N7.SquareExteriorPath

/-!
# Returning a finite exterior point to the zero-constant chart

At positive inverse exterior the true contact and width
are obtained by a common scalar division. Stability of an
original box and reality of the two contact roots are not
used for this algebraic continuation.
-/

namespace SPR.N7

open Polynomial Set

/-- The normalized square at the moved amplitude retains its
explicit evaluated form in the finite exterior coordinate. -/
theorem SquareExteriorPrices.lower_eval (A : SquareExteriorPrices) (x s : ℝ) :
    (A.lower x).eval s = ((1 - s) * x / ((1 - A.t) / A.t) - s) ^ 2 := by
  unfold SquareExteriorPrices.lower
  simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X]
  have he : (1 + A.t * x / (1 - A.t)) * s - A.t * x / (1 - A.t) =
      -((1 - s) * x / ((1 - A.t) / A.t) - s) := by
    field_simp [A.t_pos.ne', (sub_pos.mpr A.t_lt_one).ne']
    ring
  rw [he, neg_sq]

/-- For positive inverse exterior, the algebraic path makes a full
finite chart with exactly the original fixed prices. -/
theorem SquarePriceFaceChart.exterior_finite_chart (F : SquarePriceFaceChart) {r x : ℝ}
    (hr : 0 < r) (hr₀ : r ≤ F.e⁻¹) (hx : F.x ≤ x) (hx₁ : x < 1)
    (h₂ : 0 < F.exteriorPrices.i₂ x)
    (hquad : F.exteriorPrices.quadraticBudget r x = 0)
    (hwidth : ∀ j, 0 ≤ (F.exteriorPrices.width r x).coeff j) :
    ∃ V : SquarePriceFaceChart, ∀ j,
      V.U.coeff j = 0 ↔ (F.exteriorPrices.width r x).coeff j = 0 := by
  let A := F.exteriorPrices
  let H := A.lower x
  let I := A.early x
  let G := C r⁻¹ * A.contact r
  let U := C (r⁻¹ ^ 2) * A.width r x
  have he := zero_lt_one.trans F.e_gt_one
  have hr₁ : r < 1 := hr₀.trans_lt ((inv_lt_one₀ he).mpr F.e_gt_one)
  have hE : F.e ≤ r⁻¹ := by
    rw [← inv_inv F.e]
    exact inv_anti₀ hr hr₀
  have hEinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have hP : A.P = (F.p ^ 2)⁻¹ := rfl
  have hQ : A.Q = F.q ^ 2 := rfl
  have ht : A.t = F.t := rfl
  have hI₁ : 0 < A.i₁ x := A.quadraticBudget_linear_pos ⟨hr.le, hr₁.le⟩ h₂ hquad
  have hxB : x < 1 - F.q ^ 2 := A.quadraticBudget_amplitude_bound ⟨hr.le, hr₁.le⟩ hx₁.le h₂ hquad
  have hS : (C r⁻¹ - X) ^ 2 * H + singlePoleReference F.t 1 * U = G ^ 2 * I := by
    have hext : C r⁻¹ * A.exterior r = C r⁻¹ - X := by
      unfold SquareExteriorPrices.exterior
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, hEinv, map_one, one_mul]
    have h := congrArg (fun P : ℝ[X] ↦ C (r⁻¹ ^ 2) * P) (A.width_spectrum hr₁.le x)
    change C (r⁻¹ ^ 2) * ((A.exterior r) ^ 2 * H + singlePoleReference F.t 1 * A.width r x) =
      C (r⁻¹ ^ 2) * ((A.contact r) ^ 2 * I) at h
    rw [map_pow, mul_add, ← mul_assoc, ← mul_pow, hext] at h
    unfold U G
    rw [map_pow, mul_pow]
    linear_combination h
  have hGval (i : Fin 3) : G.eval (A.nodes i) = (r⁻¹ - A.nodes i) * A.ratios i := by
    unfold G
    rw [eval_mul, eval_C, A.contact_vals]
    simp only [SquareExteriorPrices.exterior, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    linear_combination -(A.nodes i * A.ratios i) * hEinv
  have hIval (i : Fin 3) : I.eval (A.nodes i) =
      (((1 - A.nodes i) * x / ((1 - F.t) / F.t) - A.nodes i) ^ 2) / (A.ratios i) ^ 2 := by
    unfold I
    rw [A.early_matches_lower, A.lower_eval, ht]
  have hU (j : ℕ) : U.coeff j = r⁻¹ ^ 2 * (A.width r x).coeff j := by
    simp [U, coeff_C_mul]
  have htop : 0 < (A.width r x).coeff 3 := by
    rw [(A.width_high_readings hr₁.le x).1]
    exact mul_pos (sq_pos_of_pos (A.g₂_pos hr₁.le)) h₂
  have hprice : F.p * x + (1 - x) / F.q < 1 := by
    have hq := F.q_pos
    have hg : 0 ≤ (x - F.x) * (1 - F.p * F.q) :=
      mul_nonneg (sub_nonneg.mpr hx)
        (sub_nonneg.mpr (mul_le_one₀ F.p_lt_one.le F.q_pos.le F.q_lt_one.le))
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [add_mul, div_mul_cancel₀ _ hq.ne']
    have hinit := mul_lt_mul_of_pos_right F.strict_price hq
    rw [add_mul, div_mul_cancel₀ _ hq.ne'] at hinit
    nlinarith only [hg, hinit]
  let V : SquarePriceFaceChart := {
    t := F.t
    e := r⁻¹
    p := F.p
    q := F.q
    x := x
    H := H
    G := G
    I := I
    U := U
    t_pos := F.t_pos
    t_lt_one := F.t_lt_one
    e_gt_one := F.e_gt_one.trans_le hE
    half_distance := F.half_distance.trans hE
    p_pos := F.p_pos
    p_lt_one := F.p_lt_one
    q_pos := F.q_pos
    q_lt_one := F.q_lt_one
    x_pos := F.x_pos.trans_le hx
    x_lt_one := hx₁
    p_bound := F.p_bound
    x_bound := hxB
    G_degree := by unfold G SquareExteriorPrices.contact; compute_degree
    I_degree := by unfold I SquareExteriorPrices.early; compute_degree
    H_degree := A.lower_degree x
    U_degree := (natDegree_C_mul_le _ _).trans (A.width_degree r x)
    I_linear_nonneg := by simpa [I, SquareExteriorPrices.early, coeff_add, coeff_X_pow] using hI₁.le
    I_top_pos := by
      simpa [I, SquareExteriorPrices.early, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_mul]
        using h₂
    U_nonneg := fun j ↦ hU j ▸ mul_nonneg (sq_nonneg _) (hwidth j)
    U_top_pos := hU 3 ▸ mul_pos (sq_pos_of_pos (inv_pos.mpr hr)) htop
    H_eval := by simpa only [ht] using A.lower_eval x
    G_zero := by simpa [SquareExteriorPrices.nodes, SquareExteriorPrices.ratios, hP,
      div_eq_mul_inv] using hGval 0
    G_first := by
      simpa [SquareExteriorPrices.nodes, SquareExteriorPrices.ratios, hQ, ht] using hGval 1
    G_last := by simpa [SquareExteriorPrices.nodes, SquareExteriorPrices.ratios] using hGval 2
    I_zero := by
      have h := hIval 0
      rw [show A.nodes 0 = 0 from rfl, show A.ratios 0 = A.P from rfl, hP] at h
      rw [h]
      field_simp [F.p_pos.ne', F.t_pos.ne', (sub_pos.mpr F.t_lt_one).ne']
      ring
    I_first := by
      have h := hIval 1
      rw [show A.nodes 1 = F.t from rfl, show A.ratios 1 = A.Q from rfl, hQ] at h
      rw [h]
      field_simp [F.q_pos.ne', F.t_pos.ne', (sub_pos.mpr F.t_lt_one).ne']
      ring
    I_last := by
      have h := hIval 2
      rw [show A.nodes 2 = 1 from rfl, show A.ratios 2 = 1 from rfl] at h
      simpa using h
    strict_price := hprice
    spectrum := hS
  }
  refine ⟨V, fun j ↦ ?_⟩
  change U.coeff j = 0 ↔ _
  rw [hU, mul_eq_zero]
  simp [hr.ne', A]

end SPR.N7
