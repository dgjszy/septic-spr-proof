import SPR.N7.CornerComparisons

/-!
# Comparison axes and the degree budgets at the physical ends

At an origin contact the common factor of the reduced pairing is divided out.
At an infinity contact the reference loses its top odd coefficient. These
are the two degree deductions used in the sign-variation argument.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The even comparison axis, with its origin factor removed if present. -/
def comparisonEven (b : ℝ[X]) : ℝ[X] :=
  if b.coeff 0 = 0 then (evenAxis b).divX else evenAxis b

/-- The other comparison axis includes the frequency-square factor unless
the whole pairing has been divided by that factor. -/
def comparisonOdd (b : ℝ[X]) : ℝ[X] :=
  if b.coeff 0 = 0 then oddAxis b else X * oddAxis b

/-- The comparison even axis removes exactly the factor of the
squared-frequency coordinate in the physical-origin case. -/
theorem evenAxis_eval_zero_case {b : ℝ[X]} (hb : b.coeff 0 = 0) (x : ℝ) :
    (evenAxis b).eval x = x * (comparisonEven b).eval x := by
  have h := X_mul_divX_add (evenAxis b)
  rw [coeff_evenAxis, pow_zero, one_mul, mul_zero, hb, C_0, add_zero] at h
  rw [comparisonEven, if_pos hb]
  simpa only [eval_mul, eval_X] using congrArg (eval x) h.symm

private theorem mul_neg_iff_pos_factor {x y : ℝ} (hx : 0 < x) : x * y < 0 ↔ y < 0 := by
  refine ⟨fun h ↦ lt_of_mul_lt_mul_left ?_ hx.le, mul_neg_of_pos_of_neg hx⟩
  rwa [mul_zero]

/-- The reduced pairing keeps global weak nonnegativity on the positive axis. -/
theorem comparison_axes_nonneg {K : Box 7} {a b : ℝ[X]} (hs : K.Stable)
    (ha : K.Contains a) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ (comparisonEven b).eval x * (evenAxis a).eval x +
      (comparisonOdd b).eval x * (oddAxis a).eval x := by
  have hp := pairing_nonneg (hs a ha) (hw a ha) (Real.sqrt x)
  rw [pairing_axes, Real.sq_sqrt hx.le] at hp
  by_cases hb : b.coeff 0 = 0
  · rw [evenAxis_eval_zero_case hb x] at hp
    simp only [comparisonOdd, if_pos hb]
    apply nonneg_of_mul_nonneg_right _ hx
    linear_combination hp
  · simp only [comparisonEven, comparisonOdd, if_neg hb, eval_mul, eval_X]
    linear_combination hp

/-- Every finite contact gives the comparison axes evaluated at the same
physical corner. Dividing the spectrum by frequency squared multiplies
the signed height by that positive squared frequency. -/
theorem FiniteContactWitness.comparison_corner {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    let b := numeratorPoly D.weak
    let x := (T.frequency i) ^ 2
    let p := (comparisonEven b).eval x
    let q := (comparisonOdd b).eval x
    let e := decide (p < 0)
    let o := decide (q < 0)
    let k := if b.coeff 0 = 0 then x * T.height i else T.height i
    p ≠ 0 ∧ q ≠ 0 ∧ k ≠ 0 ∧
      T.denominator i = parityCorner K e o ∧
      (evenEnd K e).eval x = -q * k ∧ (oddEnd K o).eval x = p * k := by
  dsimp only
  let b := numeratorPoly D.weak
  let x := (T.frequency i) ^ 2
  let p := (comparisonEven b).eval x
  let q := (comparisonOdd b).eval x
  let e := decide (p < 0)
  let o := decide (q < 0)
  let k := if b.coeff 0 = 0 then x * T.height i else T.height i
  have hphys := T.physical i hi
  have hx : 0 < x := sq_pos_of_pos hphys.1
  have hk : T.height i ≠ 0 := by
    intro hz
    have h := hphys.2.2.1
    rw [hz, mul_zero, mul_zero] at h
    exact (lt_irrefl 0) h
  obtain ⟨hF, hG, hcorner, hE, hO⟩ := T.corner_axes hs hf D hi
  change (evenAxis b).eval x ≠ 0 at hF
  change (oddAxis b).eval x ≠ 0 at hG
  have heq (h₀ : (evenAxis b).eval x < 0 ↔ p < 0) (h₁ : (oddAxis b).eval x < 0 ↔ q < 0) :
      T.denominator i = parityCorner K e o := by
    change T.denominator i = parityCorner K (decide ((evenAxis b).eval x < 0))
      (decide ((oddAxis b).eval x < 0)) at hcorner
    simpa only [h₀, h₁] using hcorner
  change p ≠ 0 ∧ q ≠ 0 ∧ k ≠ 0 ∧
    T.denominator i = parityCorner K e o ∧
    (evenEnd K e).eval x = -q * k ∧ (oddEnd K o).eval x = p * k
  by_cases hb : b.coeff 0 = 0
  · have hFa := evenAxis_eval_zero_case hb x
    have hGa : (oddAxis b).eval x = q := by simp [q, comparisonOdd, hb]
    have hneg : (evenAxis b).eval x < 0 ↔ p < 0 := by
      rw [hFa]
      exact mul_neg_iff_pos_factor hx
    have hv := heq hneg (by rw [hGa])
    refine ⟨fun hz ↦ hF (by rw [hFa]; change x * p = 0; rw [hz, mul_zero]),
      hGa ▸ hG, by simp [k, hb, hx.ne', hk], hv, ?_, ?_⟩
    · rw [hv, evenAxis_parityCorner] at hE
      change (evenEnd K e).eval x = -x * (oddAxis b).eval x * T.height i at hE
      rw [hGa] at hE
      simp only [k, if_pos hb]
      linear_combination hE
    · rw [hv, oddAxis_parityCorner] at hO
      change (oddEnd K o).eval x = (evenAxis b).eval x * T.height i at hO
      rw [hFa] at hO
      simp only [k, if_pos hb]
      linear_combination hO
  · have hFa : (evenAxis b).eval x = p := by simp [p, comparisonEven, hb]
    have hGa : q = x * (oddAxis b).eval x := by simp [q, comparisonOdd, hb]
    have hneg : (oddAxis b).eval x < 0 ↔ q < 0 := by
      rw [hGa]
      exact (mul_neg_iff_pos_factor hx).symm
    have hv := heq (by rw [hFa]) hneg
    refine ⟨hFa ▸ hF, hGa.symm ▸ mul_ne_zero hx.ne' hG, by simp [k, hb, hk], hv, ?_, ?_⟩
    · rw [hv, evenAxis_parityCorner] at hE
      change (evenEnd K e).eval x = -x * (oddAxis b).eval x * T.height i at hE
      simp only [k, if_neg hb, hGa]
      linear_combination hE
    · rw [hv, oddAxis_parityCorner] at hO
      change (oddEnd K o).eval x = (evenAxis b).eval x * T.height i at hO
      simpa only [hFa, k, if_neg hb] using hO

/-- The selected P01 comparisons and the P02 symmetric comparison have their
strict signs on every actual finite row of the canonical certificate. -/
theorem FiniteContactWitness.comparison_signs {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    let P := comparisonEven (numeratorPoly D.weak)
    let Q := comparisonOdd (numeratorPoly D.weak)
    let x := (T.frequency i) ^ 2
    let e := decide (P.eval x < 0)
    let o := decide (Q.eval x < 0)
    P.eval x * (evenComparison K P Q o).eval x < 0 ∧
      Q.eval x * (oddComparison K P Q e).eval x < 0 ∧
      P.eval x * Q.eval x * (symmetricComparison K P Q).eval x < 0 := by
  obtain ⟨hp, hq, hk, _, he, ho⟩ := T.comparison_corner hs hf D hi
  obtain ⟨hE, hO⟩ := selected_comparison_signs K _ _ hp hq hk he ho
  exact ⟨hE, hO, symmetric_comparison_sign hs hf _ _
    (sq_pos_of_pos (T.physical i hi).1) hk hp hq he ho⟩

/-- Degree budget for the odd comparison axis, dropping one degree at
either physical endpoint. The even comparison axis always has degree at most three. -/
theorem comparison_axes_degree {b : ℝ[X]} (hb : b.natDegree ≤ 7) :
    (comparisonEven b).natDegree ≤ 3 ∧
      (comparisonOdd b).natDegree ≤ (if b.coeff 0 = 0 ∨ b.coeff 7 = 0 then 3 else 4) := by
  have hE : (evenAxis b).natDegree ≤ 3 := evenAxis_degree_le hb
  have hO : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hb
  by_cases hz : b.coeff 0 = 0
  · simp only [comparisonEven, comparisonOdd, if_pos hz,
      if_pos (Or.inl hz : b.coeff 0 = 0 ∨ b.coeff 7 = 0)]
    exact ⟨natDegree_divX_le.trans hE, hO⟩
  simp only [comparisonEven, comparisonOdd, if_neg hz]
  refine ⟨hE, ?_⟩
  by_cases ht : b.coeff 7 = 0
  · rw [if_pos (Or.inr ht : b.coeff 0 = 0 ∨ b.coeff 7 = 0)]
    have h6 : b.natDegree ≤ 6 := by
      by_contra! hn
      have hn' : b.natDegree = 7 := by omega
      have hb0 : b ≠ 0 := by rintro rfl; simp at hn'
      rw [← hn', coeff_natDegree] at ht
      exact (leadingCoeff_ne_zero.mpr hb0) ht
    have hO' : (oddAxis b).natDegree ≤ 2 := oddAxis_degree_le h6
    exact (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega)
  · rw [if_neg (show ¬ (b.coeff 0 = 0 ∨ b.coeff 7 = 0) from fun h ↦ h.elim hz ht)]
    exact (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega)

private theorem end_degree (K : Box 7) (e : Bool) :
    (evenEnd K e).natDegree ≤ 3 ∧ (oddEnd K e).natDegree ≤ 3 :=
  ⟨evenAxis_degree_le (parityCorner_mem K e false).2.1.le,
    oddAxis_degree_le (parityCorner_mem K false e).2.1.le⟩

/-- Degree budgets for the four P01 comparisons and the P02 symmetric comparison. -/
theorem comparison_degree_budgets (K : Box 7) {b : ℝ[X]} (hb : b.natDegree ≤ 7) :
    let j := if b.coeff 0 = 0 ∨ b.coeff 7 = 0 then 9 else 10
    (∀ o, (evenComparison K (comparisonEven b) (comparisonOdd b) o).natDegree ≤ j) ∧
      (∀ e, (oddComparison K (comparisonEven b) (comparisonOdd b) e).natDegree ≤ j) ∧
      (symmetricComparison K (comparisonEven b) (comparisonOdd b)).natDegree ≤ j + 3 := by
  dsimp only
  obtain ⟨he, ho⟩ := comparison_axes_degree hb
  have hE (e : Bool) := (end_degree K e).1
  have hO (o : Bool) := (end_degree K o).2
  have hEs : (evenEnd K true + evenEnd K false).natDegree ≤ 3 :=
    natDegree_add_le_of_degree_le (hE true) (hE false)
  have hOs : (oddEnd K true + oddEnd K false).natDegree ≤ 3 :=
    natDegree_add_le_of_degree_le (hO true) (hO false)
  have hprod {A B : ℝ[X]} {a b : ℕ} (ha : A.natDegree ≤ a) (hb : B.natDegree ≤ b) :
      (A * B).natDegree ≤ a + b := natDegree_mul_le.trans (Nat.add_le_add ha hb)
  let k := if b.coeff 0 = 0 ∨ b.coeff 7 = 0 then 3 else 4
  let j := if b.coeff 0 = 0 ∨ b.coeff 7 = 0 then 9 else 10
  change (comparisonOdd b).natDegree ≤ k at ho
  have h₃ : 3 ≤ k := by dsimp only [k]; split_ifs <;> decide
  have hj : k + 6 = j := by dsimp only [k, j]; split_ifs <;> decide
  have he' := he.trans h₃
  change (∀ o, (evenComparison K (comparisonEven b) (comparisonOdd b) o).natDegree ≤ j) ∧
    (∀ e, (oddComparison K (comparisonEven b) (comparisonOdd b) e).natDegree ≤ j) ∧
    (symmetricComparison K (comparisonEven b) (comparisonOdd b)).natDegree ≤ j + 3
  rw [← hj]
  refine ⟨fun o ↦ ?_, fun e ↦ ?_, ?_⟩
  · have h₁ := hprod (hprod he' (hE true)) (hE false)
    have h₂ := hprod (hprod ho (hO o)) hEs
    exact natDegree_add_le_of_degree_le h₁ h₂
  · have h₁ := hprod (hprod ho (hO true)) (hO false)
    have h₂ := hprod (hprod he' (hE e)) hOs
    exact natDegree_add_le_of_degree_le h₁ h₂
  · have h₁ := hprod (hprod (hprod he' (hE true)) (hE false)) hOs
    have h₂ := hprod (hprod (hprod ho (hO true)) (hO false)) hEs
    exact natDegree_add_le_of_degree_le h₁ h₂

end

end SPR.N7
