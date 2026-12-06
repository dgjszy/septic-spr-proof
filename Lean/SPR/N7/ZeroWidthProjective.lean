import SPR.N7.EndProjectiveSpectra
import SPR.N7.SquarePriceScale

/-!
# The common projective chart at zero ordinary constant width

The three physical reference poles become zero, one and
infinity. Clearing the same denominator in the full spectrum
retains the two distinct negative physical factors and the
actual ordinary cubic width.
-/

namespace SPR.N7

open Polynomial

/-- Homogenize a quadratic with the exact multiplier (Z+B). -/
noncomputable def zeroWidthProjectiveQuadratic (B : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (B ^ 2) * growthProjectiveQuadratic B (growthRescale B⁻¹ 1 P)

/-- Homogenize the genuine ordinary width with multiplier (Z+B). -/
noncomputable def zeroWidthProjectiveWidth (B : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (B ^ 3) * growthProjectiveWidth B (growthRescale B⁻¹ 1 P)


private theorem zeroWidthProjective_multiplier {B z : ℝ} (hB : 0 < B) (hz : 0 ≤ z) :
    0 < growthProjectiveScale B z ∧
      B * growthProjectiveScale B z = z + B ∧
      B⁻¹ * growthFromProjective B z = z / (z + B) := by
  have hJ := (growthFromProjective_domain hB hz).1
  refine ⟨hJ, ?_, ?_⟩
  · unfold growthProjectiveScale
    field_simp [hB.ne']
    ring
  · unfold growthFromProjective growthProjectiveScale
    field_simp [hB.ne', (add_pos_of_nonneg_of_pos hz hB).ne', hJ.ne']
    ring

/-- Evaluation of the homogeneous quadratic before the physical
pole uses the inverse coordinate (Z/(Z+B)). -/
theorem zeroWidthProjectiveQuadratic_eval {B z : ℝ} (hB : 0 < B) (hz : 0 ≤ z)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2) :
    (zeroWidthProjectiveQuadratic B P).eval z = (z + B) ^ 2 * P.eval (z / (z + B)) := by
  obtain ⟨hJ, hmul, hdiv⟩ := zeroWidthProjective_multiplier hB hz
  have hd := (growthRescale_degree_le B⁻¹ 1 P).trans hP
  rw [zeroWidthProjectiveQuadratic, eval_mul, eval_C, growthProjectiveQuadratic_eval hd hJ.ne',
    growthRescale_eval, one_mul, hdiv, ← hmul, mul_pow]
  ring

/-- Evaluation of the homogeneous width uses the same inverse
coordinate and a third power of the exact multiplier. -/
theorem zeroWidthProjectiveWidth_eval {B z : ℝ} (hB : 0 < B) (hz : 0 ≤ z)
    {P : ℝ[X]} (hP : P.natDegree ≤ 3) :
    (zeroWidthProjectiveWidth B P).eval z = (z + B) ^ 3 * P.eval (z / (z + B)) := by
  obtain ⟨hJ, hmul, hdiv⟩ := zeroWidthProjective_multiplier hB hz
  have hd := (growthRescale_degree_le B⁻¹ 1 P).trans hP
  rw [zeroWidthProjectiveWidth, eval_mul, eval_C, growthProjectiveWidth_eval hd hJ.ne',
    growthRescale_eval, one_mul, hdiv, ← hmul, mul_pow]
  ring

/-- The full normalized spectral identity after sending the last
reference pole to infinity. The width is homogenized without
changing any of its four original coefficients. -/
theorem zeroWidth_projective_identity {t E x : ℝ} {H I G U : ℝ[X]}
    (ht : 0 < t) (ht₁ : t < 1) (hE : 1 < E)
    (hI : I.natDegree ≤ 2) (hG : G.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hH : ∀ s, H.eval s = ((1 - s) * x / ((1 - t) / t) - s) ^ 2)
    (hS : (C E - X) ^ 2 * H + singlePoleReference t 1 * U = G ^ 2 * I) :
    let B := (1 - t) / t
    let D := X + C B
    let F := X + C (B * E / (E - 1))
    let G' := C ((E - 1)⁻¹) * zeroWidthProjectiveQuadratic B G
    let I' := zeroWidthProjectiveQuadratic B I
    let U' := zeroWidthProjectiveWidth B U
    (D * F * (X - C x)) ^ 2 - G' ^ 2 * I' =
      C (B ^ 2 / ((1 + B) * (E - 1) ^ 2)) * (X * (X - 1) * U') := by
  let B := (1 - t) / t
  let D := X + C B
  let F := X + C (B * E / (E - 1))
  let G' := C ((E - 1)⁻¹) * zeroWidthProjectiveQuadratic B G
  let I' := zeroWidthProjectiveQuadratic B I
  let U' := zeroWidthProjectiveWidth B U
  have hB : 0 < B := div_pos (sub_pos.mpr ht₁) ht
  have hE₀ : 0 < E - 1 := sub_pos.mpr hE
  have hBt : B * t = 1 - t := div_mul_cancel₀ _ ht.ne'
  have hB₁ : 1 - t = B / (1 + B) := by
    apply (eq_div_iff (add_pos_of_pos_of_nonneg zero_lt_one hB.le).ne').mpr
    linear_combination -hBt
  change (D * F * (X - C x)) ^ 2 - G' ^ 2 * I' =
    C (B ^ 2 / ((1 + B) * (E - 1) ^ 2)) * (X * (X - 1) * U')
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℝ)).mono
  intro z hz
  simp only [Set.mem_setOf_eq]
  have hz₀ : 0 ≤ z := hz
  let J := z + B
  let s := z / J
  have hJ : 0 < J := add_pos_of_nonneg_of_pos hz₀ hB
  have hJs : J * s = z := mul_div_cancel₀ _ hJ.ne'
  have hEgap : J * (E - s) = (E - 1) * (z + B * E / (E - 1)) := by
    rw [mul_sub, hJs, mul_add, mul_div_cancel₀ _ hE₀.ne']
    unfold J
    ring
  have hlow : J * ((1 - s) * x / B - s) = -(z - x) := by
    have hj : J * (1 - s) = B := by rw [mul_sub, mul_one, hJs]; unfold J; ring
    rw [mul_sub, ← mul_div_assoc, ← mul_assoc, hj, hJs]
    field_simp [hB.ne']
    ring
  have htt : J * (s - t) = (1 - t) * (z - 1) := by
    rw [mul_sub, hJs]
    unfold J
    linear_combination -hBt
  have ht₀ : J * (s - 1) = -B := by rw [mul_sub, hJs, mul_one]; unfold J; ring
  have he := congrArg (eval s) hS
  simp only [singlePoleReference, eval_add, eval_sub, eval_C, eval_mul, eval_X, eval_pow,
    eval_one, hH] at he
  have he' :
      (J * (E - s)) ^ 2 * (J * ((1 - s) * x / B - s)) ^ 2 * J ^ 2 +
        (J * s) * (J * (s - t)) * (J * (s - 1)) * (J ^ 3 * U.eval s) =
        (J ^ 2 * G.eval s) ^ 2 * (J ^ 2 * I.eval s) := by
    linear_combination J ^ 6 * he
  rw [hEgap, hlow, hJs, htt, ht₀, hB₁] at he'
  simp only [D, F, G', I', U', eval_sub, eval_add, eval_C, eval_mul, eval_pow, eval_X,
    eval_one, zeroWidthProjectiveWidth_eval hB hz₀ hU,
    zeroWidthProjectiveQuadratic_eval hB hz₀ hI, zeroWidthProjectiveQuadratic_eval hB hz₀ hG]
  change (J * (z + B * E / (E - 1)) * (z - x)) ^ 2 -
    ((E - 1)⁻¹ * (J ^ 2 * G.eval s)) ^ 2 * (J ^ 2 * I.eval s) =
    B ^ 2 / ((1 + B) * (E - 1) ^ 2) * (z * (z - 1) * (J ^ 3 * U.eval s))
  have hBp : 0 < 1 + B := add_pos_of_pos_of_nonneg zero_lt_one hB.le
  field_simp [hE₀.ne', hBp.ne'] at he' ⊢
  linear_combination he'

end SPR.N7
