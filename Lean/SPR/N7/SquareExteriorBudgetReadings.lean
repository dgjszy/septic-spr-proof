import SPR.N7.SquareExteriorContactPolynomials
import SPR.N7.SquareExteriorWidthInterpolation

/-!
# The ordinary width on the exterior contact path

The high terms of the exact spectrum identify the quadratic
and cubic budgets and the normalized linear budget. The
lower residual has a fixed normalized value at the last node.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

set_option maxHeartbeats 900000 in
-- The coefficient equations require the three highest possible powers.
/-- Read the top three coefficients of an exact exterior spectrum. -/
theorem squareExterior_width_readout {t g₀ g₁ g₂ i₀ i₁ i₂ r : ℝ} {H U : ℝ[X]}
    (hH : H.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hS : (1 - C r * X) ^ 2 * H + singlePoleReference t 1 * U =
      (C g₀ + C g₁ * X + C g₂ * X ^ 2) ^ 2 * (C i₀ + C i₁ * X + C i₂ * X ^ 2)) :
    U.coeff 3 = g₂ ^ 2 * i₂ ∧
      U.coeff 2 = 2 * g₁ * g₂ * i₂ + g₂ ^ 2 * i₁ + (1 + t) * U.coeff 3 ∧
      U.coeff 1 = (g₁ ^ 2 + 2 * g₀ * g₂) * i₂ + 2 * g₁ * g₂ * i₁ + g₂ ^ 2 * i₀ -
        r ^ 2 * H.coeff 2 + (1 + t) * U.coeff 2 - t * U.coeff 3 := by
  let I : ℝ[X] := C i₀ + C i₁ * X + C i₂ * X ^ 2
  have hT : singlePoleReference t 1 = X ^ 3 - C (1 + t) * X ^ 2 + C t * X := by
    unfold singlePoleReference
    rw [map_add, map_one]
    ring
  have hShift : singlePoleReference t 1 * U =
      X ^ 3 * U - C (1 + t) * (X ^ 2 * U) + C t * (X * U) := by rw [hT]; ring
  have hLower : (1 - C r * X) ^ 2 * H = H - C (2 * r) * (X * H) +
      C (r ^ 2) * (X ^ 2 * H) := by
    rw [map_pow, map_mul, map_ofNat]
    ring
  have hPoly : (C g₀ + C g₁ * X + C g₂ * X ^ 2) ^ 2 * I =
      C (g₀ ^ 2) * I + C (2 * g₀ * g₁) * (X * I) +
      C (g₁ ^ 2 + 2 * g₀ * g₂) * (X ^ 2 * I) + C (2 * g₁ * g₂) * (X ^ 3 * I) +
      C (g₂ ^ 2) * (X ^ 4 * I) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  change (1 - C r * X) ^ 2 * H + singlePoleReference t 1 * U = _ * I at hS
  rw [hLower, hShift, hPoly] at hS
  have hI : I.natDegree ≤ 2 := by
    unfold I
    compute_degree
  have hI₀ : I.coeff 0 = i₀ := by simp [I, coeff_add, coeff_X_pow]
  have hI₁ : I.coeff 1 = i₁ := by simp [I, coeff_add, coeff_X_pow, coeff_C_mul]
  have hI₂ : I.coeff 2 = i₂ := by
    norm_num [I, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_mul]
  have he₄ := congrArg (fun P : ℝ[X] ↦ P.coeff 4) hS
  have he₅ := congrArg (fun P : ℝ[X] ↦ P.coeff 5) hS
  have he₆ := congrArg (fun P : ℝ[X] ↦ P.coeff 6) hS
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul'] at he₄ he₅ he₆
  have hzero (P : ℝ[X]) {d j : ℕ} (h : P.natDegree ≤ d) (hj : d < j) : P.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)
  norm_num at he₄ he₅ he₆
  simp only [hzero H hH (by decide : 2 < 3), hzero H hH (by decide : 2 < 4),
    hzero H hH (by decide : 2 < 5), hzero H hH (by decide : 2 < 6),
    hzero I hI (by decide : 2 < 3), hzero I hI (by decide : 2 < 4),
    hzero I hI (by decide : 2 < 5), hzero I hI (by decide : 2 < 6),
    hzero U hU (by decide : 3 < 4), hzero U hU (by decide : 3 < 5), hI₀, hI₁, hI₂,
    mul_zero, add_zero, sub_zero, zero_add, zero_sub] at he₄ he₅ he₆
  exact ⟨he₆, by linear_combination he₅, by linear_combination he₄⟩

namespace SquareExteriorPrices

variable (A : SquareExteriorPrices)

/-- The same three real nodes determine the original reference cubic. -/
theorem nodeProduct_eq : nodeProduct A.nodes = singlePoleReference A.t 1 := by
  unfold nodeProduct singlePoleReference
  rw [Fin.prod_univ_three]
  simp [nodes] <;> ring

/-- The explicit polynomial width keeps all ordinary coefficients
along the exterior path. -/
noncomputable def width (r x : ℝ) : ℝ[X] :=
  ∑ i : Fin 3, C ((A.lower x).eval (A.nodes i) / (nodeOmit A.nodes i).eval (A.nodes i)) *
    C (A.g₂ r / A.ratios i) * (X - C (A.conjugate r i)) *
    (C (1 / A.ratios i) * A.contact r + A.exterior r)

/-- The width is an ordinary cubic for the entire path. -/
theorem width_degree (r x : ℝ) : (A.width r x).natDegree ≤ 3 := by
  unfold width
  apply natDegree_sum_le_of_forall_le
  intro i _
  unfold contact exterior
  compute_degree

/-- The exact spectrum is valid also at inverse exterior zero. -/
theorem width_spectrum {r : ℝ} (hr : r ≤ 1) (x : ℝ) :
    (A.exterior r) ^ 2 * A.lower x + singlePoleReference A.t 1 * A.width r x =
      (A.contact r) ^ 2 * A.early x := by
  have hH := A.lower_degree x
  have hI : (A.early x).natDegree ≤ 2 := by unfold early; compute_degree
  have h := squareExterior_width_interpolation A.nodes_order.injective hH hI
    (fun i ↦ (A.ratios_pos i).ne') (A.early_matches_lower x) (A.contact_factor hr)
  change _ - _ = _ * A.width r x at h
  rw [A.nodeProduct_eq] at h
  linear_combination -h

set_option maxHeartbeats 1200000 in
-- Reading the displayed coefficients elaborates the normalized polynomials.
/-- The exact high-coefficient equations on the normalized path. -/
theorem width_high_readings {r : ℝ} (hr : r ≤ 1) (x : ℝ) :
    (A.width r x).coeff 3 = (A.g₂ r) ^ 2 * A.i₂ x ∧
      (A.width r x).coeff 2 = (A.g₂ r) ^ 2 * A.quadraticBudget r x ∧
      (A.width r x).coeff 1 / (A.g₂ r) ^ 2 =
        squarePriceLinearBudget A.t (A.rootSum r) (A.rootProd r)
          (A.earlyZero x) (A.i₁ x) (A.i₂ x) ((A.lower x).coeff 2)
          (A.g₂ r / r) := by
  have hg := A.g₂_pos hr
  have hH := A.lower_degree x
  have ⟨h₃, h₂, h₁⟩ :=
    squareExterior_width_readout hH (A.width_degree r x) (A.width_spectrum hr x)
  refine ⟨h₃, ?_, ?_⟩
  · rw [h₂, h₃]
    unfold quadraticBudget rootSum
    field_simp [hg.ne']
    ring
  · rw [h₁, h₂, h₃]
    unfold squarePriceLinearBudget rootSum rootProd
    rcases eq_or_ne r 0 with rfl | hn
    · simp
      field_simp [hg.ne']
      ring
    · field_simp [hg.ne', hn]
      ring

end SquareExteriorPrices

end SPR.N7
