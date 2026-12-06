import SPR.General.RadiusBound.Axes
import SPR.General.RadiusBound.Radii

/-!
# Physical half-widths and genuine endpoint polynomials

The even and odd width polynomials use nonnegative ordinary coefficients.
Their signs are inserted only when taking actual ordinary box members.
In particular, the imaginary width is divided by the positive
frequency factor to obtain the odd width polynomial.
-/
namespace SPR.General.RadiusBound

open Polynomial

noncomputable section

/-- The width vector extended by zero at and above the principal coefficient. -/
def Direction.coeff {n : ℕ} (h : Direction n) (k : ℕ) : ℝ :=
  if hk : k < n then h.width ⟨k, hk⟩ else 0

theorem Direction.coeff_nonneg {n : ℕ} (h : Direction n) (k : ℕ) : 0 ≤ h.coeff k := by
  unfold Direction.coeff
  split
  · exact h.nonneg _
  · exact le_rfl

/-- The exact unsigned ordinary width polynomial. -/
def Direction.polynomial {n : ℕ} (h : Direction n) : ℝ[X] :=
  ∑ j : Fin n, C (h.width j)*X^(j : ℕ)

theorem Direction.polynomial_coeff {n : ℕ} (h : Direction n) (k : ℕ) :
    h.polynomial.coeff k = h.coeff k := by
  classical
  unfold Direction.polynomial Direction.coeff
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < n
  · let j : Fin n := ⟨k, hk⟩
    rw [dif_pos hk, Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hi
      rw [if_neg (show k ≠ (i : ℕ) from fun e ↦ hi (Fin.ext e.symm))]
    · simp
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    rw [if_neg (show k ≠ (j : ℕ) by omega)]

/-- An even width in squared-frequency coordinates. -/
def Direction.evenWidth {n : ℕ} (h : Direction n) : ℝ[X] :=
  h.polynomial.contract 2

/-- An odd width in squared-frequency coordinates, with the frequency factor removed. -/
def Direction.oddWidth {n : ℕ} (h : Direction n) : ℝ[X] :=
  h.polynomial.divX.contract 2

theorem Direction.evenWidth_coeff {n : ℕ} (h : Direction n) (j : ℕ) :
    h.evenWidth.coeff j = h.coeff (2*j) := by
  rw [Direction.evenWidth, coeff_contract (by decide : 2 ≠ 0), h.polynomial_coeff, Nat.mul_comm]

theorem Direction.oddWidth_coeff {n : ℕ} (h : Direction n) (j : ℕ) :
    h.oddWidth.coeff j = h.coeff (2*j+1) := by
  rw [Direction.oddWidth, coeff_contract (by decide : 2 ≠ 0), coeff_divX, h.polynomial_coeff]
  rw [Nat.mul_comm j 2]

theorem Direction.evenWidth_degree_le {n : ℕ} (h : Direction n) :
    h.evenWidth.natDegree ≤ (n-1)/2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [h.evenWidth_coeff, Direction.coeff, dif_neg (by omega)]

theorem Direction.oddWidth_degree_le {n : ℕ} (h : Direction n) :
    h.oddWidth.natDegree ≤ (n-2)/2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [h.oddWidth_coeff, Direction.coeff, dif_neg (by omega)]

private theorem physical_difference {n : ℕ} {h : Direction n} {c a : ℝ[X]}
    (hc : c.Monic) (hd : c.natDegree = n) {t : ℝ} {ht : 0 ≤ t}
    (ha : (box c h t ht).Contains a) (j : ℕ) :
    |a.coeff j-c.coeff j| ≤ t*h.coeff j := by
  rcases lt_trichotomy j n with hj | hj | hj
  · have hBox := ha.2.2 ⟨j,hj⟩
    rw [Direction.coeff, dif_pos hj]
    simp only [box] at hBox
    exact abs_le.mpr ⟨by linarith only [hBox.1], by linarith only [hBox.2]⟩
  · subst j
    have hc' : c.coeff n = 1 := by rw [← hd, coeff_natDegree, hc.leadingCoeff]
    have ha' : a.coeff n = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    rw [hc', ha', sub_self, abs_zero, Direction.coeff, dif_neg (by omega), mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (p := c) (hd ▸ hj),
      coeff_eq_zero_of_natDegree_lt (p := a) (ha.2.1 ▸ hj), sub_self, abs_zero,
      Direction.coeff, dif_neg (by omega), mul_zero]

theorem eval_abs_of_coeff_domination {p q : ℝ[X]} {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ j, |p.coeff j| ≤ q.coeff j) : |p.eval x| ≤ q.eval x := by
  let m := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < m := by dsimp [m]; omega
  have hq : q.natDegree < m := by dsimp [m]; omega
  have hs (p : ℝ[X]) (hp : p.natDegree < m) :
      p.eval x = ∑ j ∈ Finset.range m, p.coeff j*x^j := by
    exact eval_eq_sum_range' hp x
  rw [hs p hp, hs q hq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
  exact mul_le_mul_of_nonneg_right (h j) (pow_nonneg hx _)

/-- The exact rectangular width bound on both physical axes. -/
theorem axis_deviations {n : ℕ} {h : Direction n} {c a : ℝ[X]}
    (hc : c.Monic) (hd : c.natDegree = n) {t : ℝ} {ht : 0 ≤ t}
    (ha : (box c h t ht).Contains a) {x : ℝ} (hx : 0 ≤ x) :
    |(evenAxis a).eval x-(evenAxis c).eval x| ≤ t*h.evenWidth.eval x ∧
    |(oddAxis a).eval x-(oddAxis c).eval x| ≤ t*h.oddWidth.eval x := by
  constructor
  · have he := eval_abs_of_coeff_domination (p := evenAxis a-evenAxis c)
      (q := C t*h.evenWidth) hx (fun j ↦ by
        rw [coeff_sub, coeff_evenAxis, coeff_evenAxis, ← mul_sub, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul, coeff_C_mul, h.evenWidth_coeff]
        exact physical_difference hc hd ha _)
    simpa using he
  · have he := eval_abs_of_coeff_domination (p := oddAxis a-oddAxis c)
      (q := C t*h.oddWidth) hx (fun j ↦ by
        rw [coeff_sub, coeff_oddAxis, coeff_oddAxis, ← mul_sub, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul, coeff_C_mul, h.oddWidth_coeff]
        exact physical_difference hc hd ha _)
    simpa using he

/-- A genuine ordinary box member that takes specified even and odd axis endpoints. -/
def axisEndpoint {n : ℕ} (c : ℝ[X]) (h : Direction n) (t σ τ : ℝ) : ℝ[X] :=
  monicPoly fun j : Fin n ↦ c.coeff j +
    t*(-1)^((j : ℕ)/2)*(if (j : ℕ)%2 = 0 then σ else τ)*h.width j

theorem axisEndpoint_mem {n : ℕ} (c : ℝ[X]) (h : Direction n)
    {t σ τ : ℝ} (ht : 0 ≤ t) (hσ : |σ| ≤ 1) (hτ : |τ| ≤ 1) :
    (box c h t ht).Contains (axisEndpoint c h t σ τ) := by
  apply Box.contains_monicPoly
  intro j
  have hm : |t*(-1 : ℝ)^((j : ℕ)/2)*(if (j : ℕ)%2=0 then σ else τ)*h.width j| ≤
      t*h.width j := by
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg ht,
      abs_of_nonneg (h.nonneg j), mul_one]
    rw [mul_right_comm]
    apply mul_le_of_le_one_right (mul_nonneg ht (h.nonneg j))
    split <;> assumption
  obtain ⟨hl, hu⟩ := abs_le.mp hm
  change (_ ≤ _) ∧ (_ ≤ _)
  simp only [box]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem coeff_axisEndpoint {n : ℕ} {c : ℝ[X]} (hc : c.Monic) (hd : c.natDegree = n)
    (h : Direction n) (t σ τ : ℝ) (j : ℕ) :
    (axisEndpoint c h t σ τ).coeff j = c.coeff j +
      t*(-1)^(j/2)*(if j%2=0 then σ else τ)*h.coeff j := by
  rcases lt_trichotomy j n with hj | hj | hj
  · unfold axisEndpoint Direction.coeff
    rw [dif_pos hj]
    exact coeff_monicPoly _ ⟨j,hj⟩
  · subst j
    obtain ⟨hM,hN⟩ := monicPoly_degree
      (fun j : Fin n ↦ c.coeff j +
        t*(-1)^((j : ℕ)/2)*(if (j : ℕ)%2=0 then σ else τ)*h.width j)
    change (axisEndpoint c h t σ τ).Monic at hM
    change (axisEndpoint c h t σ τ).natDegree = n at hN
    have h1 : (axisEndpoint c h t σ τ).coeff n = 1 := by
      have hL := hM.leadingCoeff
      rwa [leadingCoeff, hN] at hL
    have h2 : c.coeff n = 1 := by rw [← hd, coeff_natDegree, hc.leadingCoeff]
    simp [h1,h2,Direction.coeff]
  · have hN : (axisEndpoint c h t σ τ).natDegree = n := (monicPoly_degree _).2
    have hN' : (axisEndpoint c h t σ τ).natDegree < j := by rw [hN]; exact hj
    rw [coeff_eq_zero_of_natDegree_lt hN', coeff_eq_zero_of_natDegree_lt (hd ▸ hj),
      Direction.coeff, dif_neg (not_lt.mpr hj.le), mul_zero, zero_add]

/-- An ordinary endpoint translates each axis by its independently selected signed width. -/
theorem axisEndpoint_axes {n : ℕ} {c : ℝ[X]} (hc : c.Monic) (hd : c.natDegree = n)
    (h : Direction n) (t σ τ : ℝ) :
    evenAxis (axisEndpoint c h t σ τ) = evenAxis c+C (t*σ)*h.evenWidth ∧
    oddAxis (axisEndpoint c h t σ τ) = oddAxis c+C (t*τ)*h.oddWidth := by
  have hsign (j : ℕ) : (-1 : ℝ)^j*(-1)^j = 1 := by rw [← mul_pow]; norm_num
  constructor
  · ext j
    rw [coeff_evenAxis, coeff_add, coeff_evenAxis, coeff_C_mul, h.evenWidth_coeff,
      coeff_axisEndpoint hc hd]
    rw [show (2*j)/2=j by omega, if_pos (show (2*j)%2=0 by omega), mul_add]
    congr 1
    calc
      _ = ((-1 : ℝ)^j*(-1)^j)*(t*σ)*h.coeff (2*j) := by ring
      _ = _ := by rw [hsign, one_mul]
  · ext j
    rw [coeff_oddAxis, coeff_add, coeff_oddAxis, coeff_C_mul, h.oddWidth_coeff,
      coeff_axisEndpoint hc hd]
    rw [show (2*j+1)/2=j by omega, if_neg (show (2*j+1)%2≠0 by omega), mul_add]
    congr 1
    calc
      _ = ((-1 : ℝ)^j*(-1)^j)*(t*τ)*h.coeff (2*j+1) := by ring
      _ = _ := by rw [hsign, one_mul]

/-- At the supremal stable radius the physical widths are bounded by the reflected axes. -/
theorem radius_width_axis_bounds {n : ℕ} {c : ℝ[X]} (hc : c.Monic)
    (hd : c.natDegree = n) (hH : IsHurwitz c) (h : Direction n) {x : ℝ} (hx : 0 ≤ x) :
    hurwitzRadius c h*h.evenWidth.eval x ≤ (evenAxis c).eval (-x) ∧
    hurwitzRadius c h*h.oddWidth.eval x ≤ (oddAxis c).eval (-x) := by
  let R := hurwitzRadius c h
  have hw (j : ℕ) : R*h.coeff j ≤ c.coeff j := by
    by_cases hj : j<n
    · rw [Direction.coeff, dif_pos hj]
      exact hurwitzRadius_mul_width_le h hc hd hH ⟨j,hj⟩
    · rw [Direction.coeff, dif_neg hj, mul_zero]
      by_cases hj' : j≤n
      · exact (Hurwitz.hurwitz_coeff_pos hH (by rw [hc.leadingCoeff]; exact zero_lt_one)
          j (hd ▸ hj')).le
      · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ lt_of_not_ge hj')]
  have hnon (j : ℕ) : 0 ≤ R*h.coeff j :=
    mul_nonneg (hurwitzRadius_pos h hc hd hH).le (h.coeff_nonneg j)
  constructor
  · have he (j : ℕ) : ((evenAxis c).comp (-X)).coeff j = c.coeff (2*j) := by
      rw [WideBoxes.coeff_reflect_argument, coeff_evenAxis, ← mul_assoc, ← mul_pow]
      norm_num
    have h' := eval_abs_of_coeff_domination (p := C R*h.evenWidth)
      (q := (evenAxis c).comp (-X)) hx (fun j ↦ by
        rw [coeff_C_mul, h.evenWidth_coeff, he, abs_of_nonneg (hnon _)]
        exact hw _)
    exact (le_abs_self _).trans (by simpa using h')
  · have he (j : ℕ) : ((oddAxis c).comp (-X)).coeff j = c.coeff (2*j+1) := by
      rw [WideBoxes.coeff_reflect_argument, coeff_oddAxis, ← mul_assoc, ← mul_pow]
      norm_num
    have h' := eval_abs_of_coeff_domination (p := C R*h.oddWidth)
      (q := (oddAxis c).comp (-X)) hx (fun j ↦ by
        rw [coeff_C_mul, h.oddWidth_coeff, he, abs_of_nonneg (hnon _)]
        exact hw _)
    exact (le_abs_self _).trans (by simpa using h')

end
end SPR.General.RadiusBound
