import SPR.N7.SinglePoleWidthInterpolation

/-!
# The four ordinary coefficients in one conjugate-pole term

After division by the reference factor, each pole contributes
an ordinary cubic with alternating signs. Its four magnitudes
are positive when the conjugate point and contact factors are
positive.
-/

namespace SPR.N7

open Polynomial

/-- The four magnitudes of one ordinary-width basis term. -/
noncomputable def singlePoleWidthBasisMagnitude (s p g d q : ℝ) (i : Fin 4) : ℝ :=
  let J := p / g + 1 / d
  let M := s / g + 1 / d
  match i with
  | 0 => q * J
  | 1 => J + q * M
  | 2 => M + q / g
  | 3 => 1 / g

/-- Each ordinary magnitude is strict when the three relevant
pole factors and the contact sum and product are positive. -/
theorem singlePoleWidthBasisMagnitude_pos {s p g d q : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hg : 0 < g) (hd : 0 < d) (hq : 0 < q)
    (i : Fin 4) : 0 < singlePoleWidthBasisMagnitude s p g d q i := by
  have hJ := add_pos (div_pos hp hg) (one_div_pos.mpr hd)
  have hM := add_pos (div_pos hs hg) (one_div_pos.mpr hd)
  fin_cases i
  · exact mul_pos hq hJ
  · exact add_pos hJ (mul_pos hq hM)
  · exact add_pos hM (div_pos hq hg)
  · exact one_div_pos.mpr hg

/-- The four ordinary signs of a pole term are exact, including
when the term is multiplied by a signed reference mass. -/
theorem singlePoleWidthBasis_coeff {l m g d q : ℝ}
    (i : Fin 4) :
    ((X - C q) * (C g⁻¹ * singlePoleContactPair l m + C d⁻¹ * (1 - X))).coeff i.val =
      (-1 : ℝ) ^ (i.val + 1) * singlePoleWidthBasisMagnitude (l + m) (l * m) g d q i := by
  let J := (l * m) / g + 1 / d
  let M := (l + m) / g + 1 / d
  have he : (X - C q) * (C g⁻¹ * singlePoleContactPair l m + C d⁻¹ * (1 - X)) =
      C (1 / g) * X ^ 3 - C (M + q / g) * X ^ 2 +
      C (J + q * M) * X - C (q * J) := by
    unfold singlePoleContactPair J M
    simp only [div_eq_mul_inv, one_mul, map_add, map_mul]
    ring
  rw [he]
  fin_cases i <;>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num [singlePoleWidthBasisMagnitude, J, M]

end SPR.N7
