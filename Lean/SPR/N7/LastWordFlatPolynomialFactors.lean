import SPR.N7.LastWordZeroConstantFlatSpectrum
import SPR.N7.LastWordFlatHeights

/-!
# The known flat contacts give exact polynomial factors

The polynomial degrees and the actual distinct contacts determine
the two factors. At any of the three reference poles, the same
two polynomials read the same square-root distance.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The complete genuine set of distinct roots determines the factor
with the actual top coefficient. -/
theorem lastWord_factor_of_nodes {n : ℕ} {F : ℝ[X]} {t : Fin n → ℝ}
    (ht : Function.Injective t) (hd : F.natDegree ≤ n)
    (hF : ∀ i, F.eval (t i) = 0) :
    F = C (F.coeff n) * nodeProduct t := by
  by_cases hzero : F = 0
  · simp [hzero]
  obtain ⟨Q, hQ⟩ := nodeProduct_dvd ht hF
  have hn : (nodeProduct t).natDegree = n := by simp [nodeProduct_degree]
  have hne : Q ≠ 0 := by rintro rfl; exact hzero (by simp [hQ])
  have hq : Q.natDegree ≤ 0 := by
    rw [hQ, natDegree_mul (nodeProduct_monic _).ne_zero hne, hn] at hd
    omega
  have hQ₀ := eq_C_of_natDegree_le_zero hq
  have hC : F.coeff n = Q.coeff 0 := by
    conv_lhs => rw [hQ, hQ₀, coeff_mul_C]
    have hc : (nodeProduct t).coeff n = 1 :=
      (congrArg (nodeProduct t).coeff hn).symm.trans (nodeProduct_monic _).leadingCoeff
    rw [hc, one_mul]
  conv_lhs => rw [hQ, hQ₀]
  rw [hC, mul_comm]

/-- Evaluating at the first original pole gives its same distance
in both real flat polynomials, regardless of the affine tilt. -/
theorem zeroConstantFlatSpectra_first_pole {u v w S D : ℝ}
    (hu : 0 < u) (hD : 0 ≤ D) :
    let P := zeroConstantFlatSpectra u v w S D
    let x := u - u⁻¹
    P.2.eval x = lastWordFlatAmplitude x * P.1.eval x := by
  let P := zeroConstantFlatSpectra u v w S D
  let x := u - u⁻¹
  let R := directFlatR (u + v + w) (u * v * w) x
  let Q := directFlatD₀ (u + v + w) (u * v + v * w + u * w) x
  let g := directResidualG (-S) D 0 x
  have hQ : Q = R / u := by
    unfold Q R x directFlatD₀ directFlatR
    field_simp [hu.ne']
    ring
  have h₁ : P.1.eval x = Q - g * R := by
    rw [(zeroConstantFlatSpectra_eval (u := u) (v := v) (w := w) (S := S) (t := x) hD).1]
    exact (directFlat_filled (u := u) (v := v) (w := w) (g := g) (t := x)).symm
  have h₂ : P.2.eval x = -x * Q + 2 * R - g * (x * R + 2 * Q) :=
    (zeroConstantFlatSpectra_eval (u := u) (v := v) (w := w) (S := S) (t := x) hD).2
  change P.2.eval x = lastWordFlatAmplitude x * P.1.eval x
  rw [h₂, h₁, show lastWordFlatAmplitude x = u + u⁻¹ from lastWordFlat_amplitude_cayley hu, hQ]
  unfold x
  field_simp [hu.ne']
  ring

/-- The middle pole reads the same amplitude after exchanging the
two early parameters in the ordinary coefficients. -/
theorem zeroConstantFlatSpectra_middle_pole {u v w S D : ℝ}
    (hv : 0 < v) (hD : 0 ≤ D) :
    let P := zeroConstantFlatSpectra u v w S D
    let y := v - v⁻¹
    P.2.eval y = lastWordFlatAmplitude y * P.1.eval y := by
  have hsym : zeroConstantFlatSpectra u v w S D = zeroConstantFlatSpectra v u w S D := by
    simp only [zeroConstantFlatSpectra, add_comm u v, mul_comm u v]
    congr 1 <;> congr 1 <;> ring
  rw [hsym]
  exact zeroConstantFlatSpectra_first_pole hv hD

/-- The five different true contact positions factor both flat
polynomials with their exact common leading scale. -/
theorem zeroConstantFlatSpectra_exact_factors {u v w S D s a d e f : ℝ}
    (hD : 0 ≤ D) (hsa : s < a) (haf : a < f) (hde : d < e)
    (hs : (zeroConstantFlatSpectra u v w S D).2.eval s = 0)
    (ha : (zeroConstantFlatSpectra u v w S D).2.eval a = 0)
    (hf : (zeroConstantFlatSpectra u v w S D).2.eval f = 0)
    (hd : (zeroConstantFlatSpectra u v w S D).1.eval d = 0)
    (he : (zeroConstantFlatSpectra u v w S D).1.eval e = 0) :
    let P := zeroConstantFlatSpectra u v w S D
    let r := (1 + D)⁻¹
    P.1 = C r * ((X - C d) * (X - C e)) ∧
      P.2 = C (-r) * ((X - C s) * (X - C a) * (X - C f)) := by
  let P := zeroConstantFlatSpectra u v w S D
  let dNodes : Fin 2 → ℝ := ![d, e]
  let pNodes : Fin 3 → ℝ := ![s, a, f]
  have hd₀ : Function.Injective dNodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dNodes, hde.ne, hde.ne']
  have hp₀ : Function.Injective pNodes := by
    have hsf := hsa.trans haf
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [pNodes, hsa.ne, hsa.ne', haf.ne, haf.ne', hsf.ne, hsf.ne']
  obtain ⟨hDd, hPd, hDtop, hPtop⟩ := zeroConstantFlatSpectra_top (u := u) (v := v) (w := w)
    (S := S) hD
  have hd' : P.1 = C ((1 + D)⁻¹) * nodeProduct dNodes := by
    rw [← hDtop]
    apply lastWord_factor_of_nodes hd₀ hDd
    intro i
    fin_cases i <;> first | exact hd | exact he
  have hp' : P.2 = C (-(1 + D)⁻¹) * nodeProduct pNodes := by
    rw [← hPtop]
    apply lastWord_factor_of_nodes hp₀ hPd
    intro i
    fin_cases i <;> first | exact hs | exact ha | exact hf
  dsimp only
  simpa only [P, nodeProduct, Fin.prod_univ_two, Fin.prod_univ_three, dNodes, pNodes,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using And.intro hd' hp'

/-- Reading a reference pole in the two exact factors gives the
two distance products needed by the early-root estimate. -/
theorem zeroConstantFlatSpectra_pole_distance {u v w S D s a d e f x : ℝ}
    (hD : 0 ≤ D)
    (h₁ : (zeroConstantFlatSpectra u v w S D).1 =
      C ((1 + D)⁻¹) * ((X - C d) * (X - C e)))
    (h₂ : (zeroConstantFlatSpectra u v w S D).2 =
      C (-(1 + D)⁻¹) * ((X - C s) * (X - C a) * (X - C f)))
    (hEval : (zeroConstantFlatSpectra u v w S D).2.eval x =
      lastWordFlatAmplitude x * (zeroConstantFlatSpectra u v w S D).1.eval x) :
    (x - s) * (x - a) * (f - x) = (x - d) * (x - e) * lastWordFlatAmplitude x := by
  rw [h₁, h₂] at hEval
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hEval
  have hr : 0 < (1 + D)⁻¹ := inv_pos.mpr (by positivity)
  apply mul_left_cancel₀ hr.ne'
  linear_combination hEval

end SPR.N7
