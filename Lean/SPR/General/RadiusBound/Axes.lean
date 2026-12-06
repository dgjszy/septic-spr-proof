import SPR.General.RadiusBound.Radii
import SPR.General.WideBoxes.Pairing

/-!
# Even and odd parity coordinates of actual ordinary boxes

The variable in the two axis polynomials is squared frequency. Their
signs alternate with the physical coefficient index. The axis assembly
is a polynomial identity and keeps the principal coefficient explicit.
-/
namespace SPR.General.RadiusBound

open Polynomial Complex

noncomputable section

/-- The real axis polynomial (F) of the frequency value. -/
def evenAxis (p : ℝ[X]) : ℝ[X] := (p.contract 2).comp (-X)

/-- The imaginary axis polynomial (J), after removing the real frequency factor. -/
def oddAxis (p : ℝ[X]) : ℝ[X] := (p.divX.contract 2).comp (-X)

/-- Assemble an ordinary polynomial from its two signed axis polynomials. -/
def assemble (F J : ℝ[X]) : ℝ[X] :=
  expand ℝ 2 (F.comp (-X)) + X * expand ℝ 2 (J.comp (-X))

theorem coeff_evenAxis (p : ℝ[X]) (j : ℕ) :
    (evenAxis p).coeff j = (-1)^j * p.coeff (2*j) := by
  rw [evenAxis, WideBoxes.coeff_reflect_argument, coeff_contract (by decide : 2 ≠ 0)]
  rw [Nat.mul_comm]

theorem coeff_oddAxis (p : ℝ[X]) (j : ℕ) :
    (oddAxis p).coeff j = (-1)^j * p.coeff (2*j+1) := by
  rw [oddAxis, WideBoxes.coeff_reflect_argument, coeff_contract (by decide : 2 ≠ 0),
    coeff_divX]
  rw [Nat.mul_comm j 2]

private theorem sign_sq (j : ℕ) : (-1 : ℝ)^j * (-1)^j = 1 := by
  rw [← mul_pow]
  norm_num

/-- Physical even coefficients of the assembled polynomial. -/
theorem coeff_assemble_even (F J : ℝ[X]) (j : ℕ) :
    (assemble F J).coeff (2*j) = (-1)^j * F.coeff j := by
  rw [assemble, coeff_add, mul_comm X]
  have he : 2*j/2 = j := by omega
  rw [coeff_expand (by decide : 0 < 2), if_pos (by exact dvd_mul_right _ _), he,
    WideBoxes.coeff_reflect_argument]
  by_cases hz : j=0
  · subst j
    simp
  · have hh : ¬ 2 ∣ 2*j-1 := by omega
    have he' : ((expand ℝ 2 (J.comp (-X)))*X).coeff (2*j) =
        (expand ℝ 2 (J.comp (-X))).coeff (2*j-1) := by
      simpa only [show 2*j-1+1=2*j by omega] using
        coeff_mul_X (expand ℝ 2 (J.comp (-X))) (2*j-1)
    rw [he', coeff_expand (by decide : 0 < 2), if_neg hh, add_zero]

/-- Physical odd coefficients of the assembled polynomial. -/
theorem coeff_assemble_odd (F J : ℝ[X]) (j : ℕ) :
    (assemble F J).coeff (2*j+1) = (-1)^j * J.coeff j := by
  rw [assemble, coeff_add, mul_comm X, coeff_mul_X,
    coeff_expand (by decide : 0 < 2), if_neg (by omega : ¬2 ∣ 2*j+1), zero_add,
    coeff_expand (by decide : 0 < 2), if_pos (by exact dvd_mul_right _ _),
    show 2*j/2=j by omega, WideBoxes.coeff_reflect_argument]

/-- The two parity coordinates recover the original polynomial. -/
theorem assemble_axes (p : ℝ[X]) : assemble (evenAxis p) (oddAxis p) = p := by
  ext k
  by_cases h : k % 2 = 0
  · rw [show k = 2*(k/2) by omega, coeff_assemble_even, coeff_evenAxis,
      ← mul_assoc, sign_sq, one_mul]
  · rw [show k = 2*(k/2)+1 by omega, coeff_assemble_odd, coeff_oddAxis,
      ← mul_assoc, sign_sq, one_mul]

/-- Signed polynomial assembly is exact on the imaginary axis. -/
theorem value_assemble (F J : ℝ[X]) (w : ℝ) :
    Segment.value (assemble F J) (Complex.I*(w : ℂ)) =
      ((F.eval (w^2) : ℝ) : ℂ) + Complex.I*(w : ℂ)*((J.eval (w^2) : ℝ) : ℂ) := by
  let z := Complex.I * (w : ℂ)
  have he : -z^2 = ((w^2 : ℝ) : ℂ) := by
    simp [z, mul_pow]
  change aeval z (assemble F J) = _
  have hh (p : ℝ[X]) : aeval z (expand ℝ 2 (p.comp (-X))) = ((p.eval (w^2) : ℝ) : ℂ) := by
    rw [expand_aeval, aeval_comp, map_neg, aeval_X, he]
    exact aeval_ofReal (K := ℂ) p (w^2)
  simp only [assemble, map_add, map_mul, aeval_X, hh]
  rfl

/-- The real axis polynomial is the actual real part at every real frequency. -/
theorem value_evenAxis (p : ℝ[X]) (w : ℝ) :
    (Segment.value p (Complex.I*(w : ℂ))).re = (evenAxis p).eval (w^2) := by
  conv_lhs => rw [← assemble_axes p, value_assemble]
  simp [Complex.mul_re]

/-- The odd axis polynomial gives the actual imaginary part at every real frequency. -/
theorem value_oddAxis (p : ℝ[X]) (w : ℝ) :
    (Segment.value p (Complex.I*(w : ℂ))).im = w*(oddAxis p).eval (w^2) := by
  conv_lhs => rw [← assemble_axes p, value_assemble]
  simp [Complex.mul_im, Complex.mul_re]

/-- On the imaginary axis the cleared pairing is the real pairing of the two axes. -/
theorem pairing_axes (p b : ℝ[X]) (w : ℝ) :
    Segment.pairing p b w =
      (evenAxis b).eval (w^2)*(evenAxis p).eval (w^2) +
        w^2*(oddAxis b).eval (w^2)*(oddAxis p).eval (w^2) := by
  unfold Segment.pairing
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    value_evenAxis, value_evenAxis, value_oddAxis, value_oddAxis]
  ring

theorem evenAxis_degree_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (evenAxis p).natDegree ≤ n/2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_evenAxis, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2*j), mul_zero]

theorem oddAxis_degree_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (oddAxis p).natDegree ≤ (n-1)/2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_oddAxis, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2*j+1), mul_zero]

/-- A Hurwitz center has the full expected degree on its even axis. -/
theorem evenAxis_degree {p : ℝ[X]} (hp : p.Monic) (hs : IsHurwitz p) :
    (evenAxis p).natDegree = p.natDegree/2 := by
  refine (evenAxis_degree_le le_rfl).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_evenAxis]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Hurwitz.hurwitz_coeff_pos hs (by rw [hp.leadingCoeff]; exact zero_lt_one)
      _ (by omega)).ne'

/-- A positive-order Hurwitz center has the full expected degree on its odd axis. -/
theorem oddAxis_degree {p : ℝ[X]} (hp : p.Monic) (hs : IsHurwitz p)
    (hn : 0 < p.natDegree) :
    (oddAxis p).natDegree = (p.natDegree-1)/2 := by
  refine (oddAxis_degree_le le_rfl).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_oddAxis]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Hurwitz.hurwitz_coeff_pos hs (by rw [hp.leadingCoeff]; exact zero_lt_one)
      _ (by omega)).ne'

end
end SPR.General.RadiusBound
