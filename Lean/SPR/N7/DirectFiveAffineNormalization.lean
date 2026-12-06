import SPR.N7.DirectFiveDefiniteTerminal

/-!
# The affine normalization of the positive-definite residual

Translation to the real center and scaling by half the imaginary
height put the residual into the form `X^2 + 4`. The ordinary width
keeps its strict positive-frequency values and its nonnegative
derivative at the translated physical origin.
-/

namespace SPR.N7.DirectFiveGeometry.ReducedChart

open Polynomial Set

/-- The ordinate of an original coordinate in the normalized chart. -/
noncomputable def normalizedCoordinate (z s t : ℝ) : ℝ := (t - z) / s

/-- The normalized ordinary width, retaining the common cubic amplitude scale. -/
noncomputable def normalizedWidth (V : ℝ[X]) (z s : ℝ) : ℝ[X] :=
  C ((V.coeff 0 + V.coeff 1 * z + V.coeff 2 * z ^ 2) / s ^ 3) +
    C ((V.coeff 1 + 2 * V.coeff 2 * z) / s ^ 2) * X + C (V.coeff 2 / s) * X ^ 2

private theorem width_quadratic_eval {V : ℝ[X]} (hV : V.natDegree ≤ 2) (t : ℝ) :
    V.eval t = V.coeff 0 + V.coeff 1 * t + V.coeff 2 * t ^ 2 := by
  rw [eval_eq_sum_range' (show V.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]

/-- Evaluating the normalized width returns the original width at
the inverse affine coordinate, divided by the common scale. -/
theorem normalizedWidth_eval {V : ℝ[X]} (hV : V.natDegree ≤ 2)
    {z s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    (normalizedWidth V z s).eval t = V.eval (z + s * t) / s ^ 3 := by
  rw [width_quadratic_eval hV]
  simp only [normalizedWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  field_simp [hs]
  ring

/-- The width derivative at the normalized physical origin has the
original linear coefficient and a positive scaling factor. -/
theorem normalizedWidth_derivative_at_origin (V : ℝ[X]) {z s : ℝ} (hs : s ≠ 0) :
    (normalizedWidth V z s).derivative.eval (normalizedCoordinate z s 0) =
      V.coeff 1 / s ^ 2 := by
  simp only [normalizedWidth, normalizedCoordinate, derivative_add, derivative_mul,
    derivative_pow, derivative_C, derivative_X, zero_mul, zero_add,
    eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, zero_sub]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [hs]
  ring

private theorem normalizedTriple_eval (x y z₀ z s t : ℝ) (hs : s ≠ 0) :
    (sourceTriple (normalizedCoordinate z s x) (normalizedCoordinate z s y)
      (normalizedCoordinate z s z₀)).eval t =
      (sourceTriple x y z₀).eval (z + s * t) / s ^ 3 := by
  rw [sourceTriple_eval, sourceTriple_eval]
  unfold normalizedCoordinate
  field_simp [hs]
  ring

/-- After the exact affine normalization, the spectral identity has
the fixed residual `X^2 + 4`, with the same three reference poles
and the two lower contact factors in the new coordinate. -/
theorem definite_spectrum_normalization {F : DirectFiveGeometry} {w : ℝ}
    (E : F.ReducedChart w) {z ε : ℝ} (hε : 0 < ε)
    (hH : E.H = (X - C z) ^ 2 + C (ε ^ 2)) :
    let s := ε / 2
    let r := normalizedCoordinate z s
    let U := sourceTriple (r F.u) (r F.v) (r w)
    let D := sourceTriple (r E.c₁) (r E.c₂) (r E.c₃)
    let A := (X - C (r F.a)) * (X - C (r F.b))
    let W := normalizedWidth E.width z s
    U ^ 2 - D * W = A ^ 2 * (X ^ 2 + C 4) := by
  dsimp only
  let s := ε / 2
  let r := normalizedCoordinate z s
  have hs : 0 < s := by unfold s; positivity
  have hV : E.width.natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans E.width_degree
  apply Polynomial.funext
  intro t
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_C]
  rw [normalizedTriple_eval _ _ _ _ _ _ hs.ne', normalizedTriple_eval _ _ _ _ _ _ hs.ne',
    normalizedWidth_eval hV hs.ne']
  have he := congrArg (eval (z + s * t)) E.spectrum_difference
  rw [hH] at he
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at he
  change (sourceTriple F.u F.v w).eval (z + s * t) ^ 2 -
      (sourceTriple E.c₁ E.c₂ E.c₃).eval (z + s * t) * E.width.eval (z + s * t) =
    F.jets.doubleContact.eval (z + s * t) ^ 2 * ((z + s * t - z) ^ 2 + ε ^ 2) at he
  simp only [DirectFiveJets.doubleContact, jets, directFiveBaseJets, eval_mul, eval_sub,
    eval_C, eval_X] at he
  let u := (sourceTriple F.u F.v w).eval (z + s * t)
  let d := (sourceTriple E.c₁ E.c₂ E.c₃).eval (z + s * t)
  let v := E.width.eval (z + s * t)
  let a := (z + s * t - F.a) * (z + s * t - F.b)
  change (u / s ^ 3) ^ 2 - d / s ^ 3 * (v / s ^ 3) =
    ((t - r F.a) * (t - r F.b)) ^ 2 * (t ^ 2 + 4)
  have ha : (t - r F.a) * (t - r F.b) = a / s ^ 2 := by
    unfold r normalizedCoordinate a
    field_simp [hs.ne']
    ring
  have heat : u ^ 2 - d * v = a ^ 2 * (s ^ 2 * (t ^ 2 + 4)) := by
    change u ^ 2 - d * v = a ^ 2 * ((z + s * t - z) ^ 2 + ε ^ 2) at he
    rw [he]
    have hε₂ : ε = 2 * s := by unfold s; ring
    rw [hε₂]
    ring
  rw [ha]
  calc
    _ = (u ^ 2 - d * v) / s ^ 6 := by
      field_simp [hs.ne']
    _ = _ := by
      rw [heat]
      field_simp [hs.ne']

end SPR.N7.DirectFiveGeometry.ReducedChart
