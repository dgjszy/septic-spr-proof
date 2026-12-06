import SPR.N7.EndpointCertificate.PowerBasis

/-!
# Clearing known positive denominators in an exact power expansion

One coordinate is polynomial, and the other two are rational.
Each input monomial is multiplied by the same two denominator
powers. The resulting sparse polynomial is interpreted by
a finite-sum proof, independent of coefficient generation.
-/

namespace SPR.N7.EndpointCertificate

/-- A rational coordinate represented by two power polynomials. -/
structure PowerFraction where
  numerator : PowerBasis
  denominator : PowerBasis

/-- The denominator-cleared image of one ordinary monomial. -/
def clearPowerTerm (A : PowerBasis) (D M : PowerFraction) (degD degM : ℕ) (a : Term) :
    PowerBasis :=
  PowerBasis.constant a.coeff * A ^ a.index.1 *
    D.numerator ^ a.index.2.1 * D.denominator ^ (degD - a.index.2.1) *
    M.numerator ^ a.index.2.2 * M.denominator ^ (degM - a.index.2.2)

/-- Sum the exact cleared image of the original finite power data. -/
def clearPower (A : PowerBasis) (D M : PowerFraction) (degD degM : ℕ) : List Term → PowerBasis
  | [] => PowerBasis.constant 0
  | a :: p => clearPowerTerm A D M degD degM a + clearPower A D M degD degM p

/-- One monomial has exactly the same two positive denominator powers. -/
theorem clearPowerTerm_eval (A : PowerBasis) (D M : PowerFraction) (degD degM : ℕ)
    (p : Term) (hpD : p.index.2.1 ≤ degD) (hpM : p.index.2.2 ≤ degM)
    (x y z : ℝ) (hD : D.denominator.eval x y z ≠ 0) (hM : M.denominator.eval x y z ≠ 0) :
    (clearPowerTerm A D M degD degM p).eval x y z =
      D.denominator.eval x y z ^ degD * M.denominator.eval x y z ^ degM *
        ((p.coeff : ℝ) * PowerBasis.power (A.eval x y z)
          (D.numerator.eval x y z / D.denominator.eval x y z)
          (M.numerator.eval x y z / M.denominator.eval x y z) p.index) := by
  simp only [clearPowerTerm, PowerBasis.eval_mul, PowerBasis.eval_constant, PowerBasis.eval_pow,
    PowerBasis.power, div_pow]
  let b := D.denominator.eval x y z
  let c := M.denominator.eval x y z
  have hb : b ^ degD = b ^ (degD - p.index.2.1) * b ^ p.index.2.1 := by
    rw [← pow_add, Nat.sub_add_cancel hpD]
  have hc : c ^ degM = c ^ (degM - p.index.2.2) * c ^ p.index.2.2 := by
    rw [← pow_add, Nat.sub_add_cancel hpM]
  change (p.coeff : ℝ) * A.eval x y z ^ p.index.1 * D.numerator.eval x y z ^ p.index.2.1 *
      b ^ (degD - p.index.2.1) * M.numerator.eval x y z ^ p.index.2.2 *
      c ^ (degM - p.index.2.2) =
    b ^ degD * c ^ degM *
      ((p.coeff : ℝ) * (A.eval x y z ^ p.index.1 *
        (D.numerator.eval x y z ^ p.index.2.1 / b ^ p.index.2.1) *
        (M.numerator.eval x y z ^ p.index.2.2 / c ^ p.index.2.2)))
  rw [hb, hc]
  let b₀ := b ^ p.index.2.1
  let c₀ := c ^ p.index.2.2
  let e₁ := A.eval x y z ^ p.index.1
  let e₂ := D.numerator.eval x y z ^ p.index.2.1
  let e₃ := M.numerator.eval x y z ^ p.index.2.2
  let b₁ := b ^ (degD - p.index.2.1)
  let c₁ := c ^ (degM - p.index.2.2)
  have hb₀ : b₀ ≠ 0 := pow_ne_zero _ hD
  have hc₀ : c₀ ≠ 0 := pow_ne_zero _ hM
  change (p.coeff : ℝ) * e₁ * e₂ * b₁ * e₃ * c₁ =
    (b₁ * b₀) * (c₁ * c₀) * ((p.coeff : ℝ) * (e₁ * (e₂ / b₀) * (e₃ / c₀)))
  field_simp [hb₀, hc₀]

/-- The exact common clearing factor for the two denominators
and the full original power evaluation. -/
theorem clearPower_eval (A : PowerBasis) (D M : PowerFraction) (degD degM : ℕ)
    (p : List Term) (hpD : ∀ a ∈ p, a.index.2.1 ≤ degD)
    (hpM : ∀ a ∈ p, a.index.2.2 ≤ degM)
    (x y z : ℝ) (hD : D.denominator.eval x y z ≠ 0) (hM : M.denominator.eval x y z ≠ 0) :
    (clearPower A D M degD degM p).eval x y z =
      D.denominator.eval x y z ^ degD * M.denominator.eval x y z ^ degM *
        weighted (PowerBasis.power (A.eval x y z)
          (D.numerator.eval x y z / D.denominator.eval x y z)
          (M.numerator.eval x y z / M.denominator.eval x y z)) p := by
  induction p with
  | nil => simp [clearPower]
  | cons a p ih =>
    rw [clearPower, PowerBasis.eval_add, weighted_cons,
      clearPowerTerm_eval A D M degD degM a (hpD a List.mem_cons_self) (hpM a List.mem_cons_self)
        x y z hD hM,
      ih (fun b hb ↦ hpD b (List.mem_cons_of_mem a hb)) (fun b hb ↦ hpM b (List.mem_cons_of_mem a hb))]
    ring

end SPR.N7.EndpointCertificate
