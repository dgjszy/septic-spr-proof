import SPR.N7.DirectFiveContactPolynomial
import SPR.N7.DirectFiveHyperbolic

/-!
# The exact reciprocal width of the normalized chart

The two sheets use the same quadratic cofactor at reciprocal
parameters. Their product determines the whole ordinary width.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

/-- The quadratic factor of the normalized width after removing the
common positive amplitude. -/
noncomputable def reciprocalWidth (s d : ℝ) : ℝ[X] :=
  C d * X ^ 2 + C (s * (d - 1)) * X + C ((1 + d) ^ 2 - s ^ 2)

/-- The two sheet values in the positive parameter coordinate. -/
theorem direct_contact_sheet_values {u v w a b s d : ℝ} {r : Fin 3 → ℝ}
    (hP : fiveContactPolynomial u v w a b =
      C (-2) * nodeProduct r * (X ^ 2 + C s * X + C d))
    {q : ℝ} (hq : q ≠ 0) :
    let t := headCoordinate q
    let U := (sourceTriple u v w).eval t
    let E := (t - a) * (t - b) * (q + q⁻¹)
    U - E = -2 * ((q - r 0) * (q - r 1) * (q - r 2)) * (q ^ 2 + s * q + d) / q ^ 2 ∧
    U + E = 2 * ((1 + q * r 0) * (1 + q * r 1) * (1 + q * r 2)) *
      (1 - s * q + d * q ^ 2) / q ^ 3 := by
  have hfirst (p : ℝ) (hp : p ≠ 0) :
      (sourceTriple u v w).eval (headCoordinate p) -
        (headCoordinate p - a) * (headCoordinate p - b) * (p + p⁻¹) =
      -2 * ((p - r 0) * (p - r 1) * (p - r 2)) * (p ^ 2 + s * p + d) / p ^ 2 := by
    have h := fiveContactPolynomial_eval u v w a b hp
    rw [hP] at h
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_nodeProduct,
      Fin.prod_univ_three] at h
    apply (eq_div_iff (pow_ne_zero _ hp)).mpr
    linear_combination -h
  refine ⟨hfirst q hq, ?_⟩
  dsimp only
  have h := hfirst (-q⁻¹) (neg_ne_zero.mpr (inv_ne_zero hq))
  rw [(head_reflection q).1] at h
  have hmag : -q⁻¹ + (-q⁻¹)⁻¹ = -(q + q⁻¹) := (head_reflection q).2
  rw [hmag] at h
  have he :
      -2 * ((-q⁻¹ - r 0) * (-q⁻¹ - r 1) * (-q⁻¹ - r 2)) *
          ((-q⁻¹) ^ 2 + s * (-q⁻¹) + d) / (-q⁻¹) ^ 2 =
        2 * ((1 + q * r 0) * (1 + q * r 1) * (1 + q * r 2)) *
          (1 - s * q + d * q ^ 2) / q ^ 3 := by
    field_simp [hq]
    ring
  rw [he] at h
  linear_combination h

/-- The reciprocal quadratic product evaluates to the same ordinary
width at the actual real coordinate. -/
theorem reciprocalWidth_eval_parameter (s d : ℝ) {q : ℝ} (hq : q ≠ 0) :
    (reciprocalWidth s d).eval (headCoordinate q) =
      (q ^ 2 + s * q + d) * (1 - s * q + d * q ^ 2) / q ^ 2 := by
  simp only [reciprocalWidth, headCoordinate, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [hq]
  ring

private theorem reference_eval_parameter (r : Fin 3 → ℝ)
    (hr : ∀ i, r i ≠ 0) {q : ℝ} (hq : q ≠ 0) :
    (sourceTriple (headCoordinate (r 0)) (headCoordinate (r 1)) (headCoordinate (r 2))).eval
        (headCoordinate q) =
      -((q - r 0) * (q - r 1) * (q - r 2)) *
        ((1 + q * r 0) * (1 + q * r 1) * (1 + q * r 2)) /
          (q ^ 3 * (r 0 * r 1 * r 2)) := by
  have hh (p : ℝ) (hp : p ≠ 0) :
      headCoordinate p - headCoordinate q = -(q - p) * (1 + q * p) / (q * p) := by
    unfold headCoordinate
    field_simp [hq, hp]
    ring
  rw [sourceTriple_eval, hh _ (hr 0), hh _ (hr 1), hh _ (hr 2)]
  field_simp [hq, hr 0, hr 1, hr 2]

/-- The exact positive-definite spectral identity pins down every
coefficient of the normalized width. -/
theorem direct_reciprocal_width_factor {u v w a b s d : ℝ} {r : Fin 3 → ℝ}
    (hr : ∀ i, 0 < r i) {W : ℝ[X]}
    (hP : fiveContactPolynomial u v w a b =
      C (-2) * nodeProduct r * (X ^ 2 + C s * X + C d))
    (hS :
      let U := sourceTriple u v w
      let D := sourceTriple (headCoordinate (r 0)) (headCoordinate (r 1)) (headCoordinate (r 2))
      let A := (X - C a) * (X - C b)
      U ^ 2 - D * W = A ^ 2 * (X ^ 2 + C 4)) :
    W = C (4 * r 0 * r 1 * r 2) * reciprocalWidth s d := by
  let D := sourceTriple (headCoordinate (r 0)) (headCoordinate (r 1)) (headCoordinate (r 2))
  let T := max (headCoordinate (r 0)) (max (headCoordinate (r 1)) (headCoordinate (r 2)))
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite T).mono
  intro t ht
  have htt : T < t := ht
  let q := positiveHeadParameter t
  have hq : 0 < q := positiveHeadParameter_pos t
  have hqt : headCoordinate q = t := headCoordinate_positiveHeadParameter t
  have hD : D.eval t ≠ 0 := by
    have h₁ := (le_max_left (headCoordinate (r 0)) _).trans_lt htt
    have h₂ := ((le_max_left (headCoordinate (r 1)) _).trans (le_max_right _ _)).trans_lt htt
    have h₃ := ((le_max_right _ (headCoordinate (r 2))).trans (le_max_right _ _)).trans_lt htt
    rw [show D = sourceTriple _ _ _ by rfl, sourceTriple_eval]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁.ne) (sub_ne_zero.mpr h₂.ne))
      (sub_ne_zero.mpr h₃.ne)
  obtain ⟨hX, hY⟩ := direct_contact_sheet_values hP hq.ne'
  rw [hqt] at hX hY
  let U := (sourceTriple u v w).eval t
  let A := (t - a) * (t - b)
  let Xval := U - A * (q + q⁻¹)
  let Yval := U + A * (q + q⁻¹)
  have hqSq : (q + q⁻¹) ^ 2 = t ^ 2 + 4 := by
    rw [show q + q⁻¹ = headMagnitude q from rfl, headMagnitude_eq_sqrt hq, hqt,
      Real.sq_sqrt (by positivity)]
  have heS := congrArg (eval t) hS
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at heS
  change U ^ 2 - D.eval t * W.eval t = A ^ 2 * (t ^ 2 + 4) at heS
  have hactual : D.eval t * W.eval t = Xval * Yval := by
    unfold Xval Yval
    rw [← hqSq] at heS
    linear_combination -heS
  have hDq := reference_eval_parameter r (fun i ↦ (hr i).ne') hq.ne'
  rw [hqt] at hDq
  have hWq := reciprocalWidth_eval_parameter s d hq.ne'
  rw [hqt] at hWq
  have htarget : Xval * Yval = D.eval t * ((4 * r 0 * r 1 * r 2) *
      (reciprocalWidth s d).eval t) := by
    let P₁ := (q - r 0) * (q - r 1) * (q - r 2)
    let P₂ := (1 + q * r 0) * (1 + q * r 1) * (1 + q * r 2)
    let U₀ := q ^ 2 + s * q + d
    let V₀ := 1 - s * q + d * q ^ 2
    let R := r 0 * r 1 * r 2
    have hR : 0 < R := mul_pos (mul_pos (hr 0) (hr 1)) (hr 2)
    have hk : 4 * r 0 * r 1 * r 2 = 4 * R := by unfold R; ring
    rw [show Xval = -2 * P₁ * U₀ / q ^ 2 from hX,
      show Yval = 2 * P₂ * V₀ / q ^ 3 from hY,
      show D.eval t = -P₁ * P₂ / (q ^ 3 * R) from hDq,
      show (reciprocalWidth s d).eval t = U₀ * V₀ / q ^ 2 from hWq, hk]
    field_simp [hq.ne', hR.ne']
    norm_num
    ac_rfl
  change W.eval t = (C (4 * r 0 * r 1 * r 2) * reciprocalWidth s d).eval t
  rw [eval_mul, eval_C]
  exact mul_left_cancel₀ hD (hactual.trans htarget)

end SPR.N7
