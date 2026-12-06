import SPR.N7.EndProjectiveCoordinate
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots

/-!
# Homogenizing the single-end quadratic residuals and cubic width

The real polynomial identities are valid at the projective
coordinate. The positive original width becomes an ordinary
polynomial with nonnegative coefficients.
-/

namespace SPR.N7

open Polynomial

/-- The affine multiplier viewed as a polynomial. -/
noncomputable def growthScalePoly (d : ℝ) : ℝ[X] := 1 + C (1 / d) * X

/-- The projective transform of a degree-two residual. -/
noncomputable def growthProjectiveQuadratic (d : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (P.coeff 0) * growthScalePoly d ^ 2 + C (P.coeff 1) * X * growthScalePoly d +
    C (P.coeff 2) * X ^ 2

/-- The projective transform of the actual degree-at-most-three width. -/
noncomputable def growthProjectiveWidth (d : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (P.coeff 0) * growthScalePoly d ^ 3 + C (P.coeff 1) * X * growthScalePoly d ^ 2 +
    C (P.coeff 2) * X ^ 2 * growthScalePoly d + C (P.coeff 3) * X ^ 3

/-- The polynomial multiplier evaluates to the same coordinate scale. -/
theorem growthScalePoly_eval (d x : ℝ) :
    (growthScalePoly d).eval x = growthProjectiveScale d x := by
  simp only [growthScalePoly, growthProjectiveScale, eval_add, eval_one, eval_mul, eval_C, eval_X,
    div_eq_mul_inv, one_mul]
  rw [mul_comm d⁻¹ x]

/-- Away from its pole, the transformed quadratic is the original
quadratic read at the inverse coordinate times the squared scale. -/
theorem growthProjectiveQuadratic_eval {P : ℝ[X]} (hP : P.natDegree ≤ 2)
    {d x : ℝ} (hJ : growthProjectiveScale d x ≠ 0) :
    (growthProjectiveQuadratic d P).eval x =
      growthProjectiveScale d x ^ 2 * P.eval (growthFromProjective d x) := by
  rw [eval_eq_sum_range' (show P.natDegree < 3 by omega)]
  simp only [growthProjectiveQuadratic, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    growthScalePoly_eval, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one]
  unfold growthFromProjective
  field_simp [hJ]

/-- The homogenized quadratic inherits nonnegativity on the full real
line, including the point where the affine multiplier vanishes. -/
theorem growthProjectiveQuadratic_nonneg {P : ℝ[X]} (hP : P.natDegree ≤ 2)
    (h₂ : 0 ≤ P.coeff 2) (h : ∀ t, 0 ≤ P.eval t) (d x : ℝ) :
    0 ≤ (growthProjectiveQuadratic d P).eval x := by
  by_cases hJ : growthProjectiveScale d x = 0
  · simp only [growthProjectiveQuadratic, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      growthScalePoly_eval, hJ, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add]
    exact mul_nonneg h₂ (sq_nonneg x)
  · rw [growthProjectiveQuadratic_eval hP hJ]
    exact mul_nonneg (sq_nonneg _) (h _)

/-- The width transform is exactly cubic homogenization at every
finite point where the inverse coordinate is defined. -/
theorem growthProjectiveWidth_eval {P : ℝ[X]} (hP : P.natDegree ≤ 3)
    {d x : ℝ} (hJ : growthProjectiveScale d x ≠ 0) :
    (growthProjectiveWidth d P).eval x =
      growthProjectiveScale d x ^ 3 * P.eval (growthFromProjective d x) := by
  rw [eval_eq_sum_range' (show P.natDegree < 4 by omega)]
  simp only [growthProjectiveWidth, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    growthScalePoly_eval, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one]
  unfold growthFromProjective
  field_simp [hJ]

private theorem coeff_nonneg_mul {P Q : ℝ[X]} (hP : ∀ i, 0 ≤ P.coeff i)
    (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) : 0 ≤ (P * Q).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hP q.1) (hQ q.2)

private theorem growthScalePoly_coeff_nonneg {d : ℝ} (hd : 0 < d) (i : ℕ) :
    0 ≤ (growthScalePoly d).coeff i := by
  simp only [growthScalePoly, coeff_add, coeff_one, coeff_C_mul, coeff_X]
  split_ifs <;> positivity

private theorem growthScalePoly_pow_coeff_nonneg {d : ℝ} (hd : 0 < d) (m i : ℕ) :
    0 ≤ (growthScalePoly d ^ m).coeff i := by
  induction m generalizing i with
  | zero =>
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ]
    exact coeff_nonneg_mul ih (growthScalePoly_coeff_nonneg hd) i

/-- Each ordinary coefficient remains nonnegative after the
width transform, including the terms induced by lower degrees. -/
theorem growthProjectiveWidth_coeff_nonneg {P : ℝ[X]} {d : ℝ} (hd : 0 < d)
    (hP : ∀ i, 0 ≤ P.coeff i) (i : ℕ) : 0 ≤ (growthProjectiveWidth d P).coeff i := by
  have hX (n j : ℕ) : 0 ≤ (X ^ n : ℝ[X]).coeff j := by
    simp only [coeff_X_pow]
    split_ifs <;> norm_num
  have hm (j n k : ℕ) : 0 ≤ (C (P.coeff j) * X ^ n).coeff k := by
    rw [coeff_C_mul]
    exact mul_nonneg (hP j) (hX n k)
  have hm₁ (k : ℕ) : 0 ≤ (C (P.coeff 1) * X).coeff k := by
    simpa only [pow_one] using hm 1 1 k
  simp only [growthProjectiveWidth, coeff_add, coeff_C_mul]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (hP 0) (growthScalePoly_pow_coeff_nonneg hd 3 i))
    (coeff_nonneg_mul hm₁ (growthScalePoly_pow_coeff_nonneg hd 2) i))
    (coeff_nonneg_mul (hm 2 2) (growthScalePoly_coeff_nonneg hd) i))
    (mul_nonneg (hP 3) (hX 3 i))

/-- The top coefficient is the original value at the terminal
contact divided by the cube of that contact. -/
theorem growthProjectiveWidth_coeff_three {P : ℝ[X]} (hP : P.natDegree ≤ 3)
    {d : ℝ} (hd : 0 < d) :
    (growthProjectiveWidth d P).coeff 3 = P.eval d / d ^ 3 := by
  let J := growthScalePoly d
  have hJc : J.coeff 1 = 1 / d := by
    simp only [J, growthScalePoly, coeff_add, coeff_one, coeff_C_mul, coeff_X]
    norm_num
  have hJd₁ : J.natDegree ≤ 1 := by unfold J growthScalePoly; compute_degree
  have hJd := natDegree_eq_of_le_of_coeff_ne_zero hJd₁ (by rw [hJc]; positivity)
  have hJl : J.leadingCoeff = 1 / d := (congrArg J.coeff hJd).trans hJc
  have hc (m : ℕ) : (J ^ m).coeff m = (1 / d) ^ m := by
    have he : (J ^ m).natDegree = m := by rw [natDegree_pow, hJd, mul_one]
    calc
      _ = (J ^ m).leadingCoeff := (congrArg (J ^ m).coeff he).symm.trans coeff_natDegree
      _ = _ := by rw [leadingCoeff_pow, hJl]
  have hXJ₂ : (X * J ^ 2).coeff 3 = (J ^ 2).coeff 2 := coeff_X_mul _ 2
  have hX₂J : (X ^ 2 * J).coeff 3 = J.coeff 1 := coeff_X_pow_mul _ 2 1
  have hX₃ : (X ^ 3 : ℝ[X]).coeff 3 = 1 := by rw [coeff_X_pow, if_pos rfl]
  change (C (P.coeff 0) * J ^ 3 + C (P.coeff 1) * X * J ^ 2 +
    C (P.coeff 2) * X ^ 2 * J + C (P.coeff 3) * X ^ 3).coeff 3 = _
  simp only [mul_assoc, coeff_add, coeff_C_mul, hc 3, hXJ₂, hX₂J, hX₃, hc 2, hJc]
  rw [eval_eq_sum_range' (show P.natDegree < 4 by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  field_simp [hd.ne']

end SPR.N7

/-!
# The contact identity after moving the last contact to infinity

The transformed equation follows from the same original spectral
difference, with the exact three positive width multipliers and
the two scaled quadratic residuals.
-/

namespace SPR.N7

open Polynomial Set

/-- The actual four-contact identity persists under the single common
projective coordinate, with the last double factor removed. -/
theorem growthProjective_spectrum_identity {u v l m c d : ℝ} {H I U : ℝ[X]}
    (hd : 0 < d) (hu : u < d) (hv : v < d) (hl : l < d) (hm : m < d) (hc : c < d)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hS : ((X - C c) * (X - C d)) ^ 2 * H +
        X * ((X - C u) * (X - C v)) * U = ((X - C l) * (X - C m)) ^ 2 * I) :
    let φ := growthToProjective d
    let a (t : ℝ) := 1 - t / d
    let H' := C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H
    let I' := C ((a l * a m) ^ 2) * growthProjectiveQuadratic d I
    let U' := C (a u * a v) * growthProjectiveWidth d U
    (X - C (φ c)) ^ 2 * H' +
      X * ((X - C (φ u)) * (X - C (φ v))) * U' =
        ((X - C (φ l)) * (X - C (φ m))) ^ 2 * I' := by
  let φ := growthToProjective d
  let a (t : ℝ) := 1 - t / d
  apply eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℝ)).mono
  intro x hx
  let J := growthProjectiveScale d x
  let t := growthFromProjective d x
  have hJ : 0 < J := (growthFromProjective_domain hd hx).1
  have htJ : J * t = x := mul_div_cancel₀ _ hJ.ne'
  have hp {y : ℝ} (hy : y < d) : J * (t - y) = a y * (x - φ y) :=
    growthProjective_factor hd.ne' hy.ne hJ.ne'
  have hlast : J * (t - d) = -d := growthProjective_last_factor hd.ne' hJ.ne'
  have he := congrArg (eval t) hS
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X] at he
  change
    ((X - C (φ c)) ^ 2 * (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H) +
      X * ((X - C (φ u)) * (X - C (φ v))) * (C (a u * a v) * growthProjectiveWidth d U)).eval x =
      (((X - C (φ l)) * (X - C (φ m))) ^ 2 *
        (C ((a l * a m) ^ 2) * growthProjectiveQuadratic d I)).eval x
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X,
    growthProjectiveQuadratic_eval hH hJ.ne', growthProjectiveQuadratic_eval hI hJ.ne',
    growthProjectiveWidth_eval hU hJ.ne']
  change
    (x - φ c) ^ 2 * (d ^ 2 * a c ^ 2 * (J ^ 2 * H.eval t)) +
      x * ((x - φ u) * (x - φ v)) * (a u * a v * (J ^ 3 * U.eval t)) =
      ((x - φ l) * (x - φ m)) ^ 2 * ((a l * a m) ^ 2 * (J ^ 2 * I.eval t))
  calc
    _ = (a c * (x - φ c) * (-d)) ^ 2 * (J ^ 2 * H.eval t) +
        x * ((a u * (x - φ u)) * (a v * (x - φ v))) * (J ^ 3 * U.eval t) := by ring
    _ = J ^ 6 * (((t - c) * (t - d)) ^ 2 * H.eval t +
        t * ((t - u) * (t - v)) * U.eval t) := by
      rw [← hp hc, ← hlast, ← hp hu, ← hp hv, ← htJ]
      ring
    _ = J ^ 6 * (((t - l) * (t - m)) ^ 2 * I.eval t) := by rw [he]
    _ = ((J * (t - l)) * (J * (t - m))) ^ 2 * (J ^ 2 * I.eval t) := by ring
    _ = _ := by rw [hp hl, hp hm]; ring

end SPR.N7
