import SPR.N7.EndpointCertificate.IntegerPowerSemantics

/-!
# Reading compact integer expressions as ordinary real polynomials

Each operation and each fixed atom has the same real evaluation as
the original ordinary power notation.
-/

namespace SPR.N7.EndpointCertificate

namespace IntegralPowerCircuit

/-- Real evaluation of one compact circuit. -/
noncomputable def realValue (p : IntegralPowerCircuit) (x y z : ℝ) : ℝ :=
  p.test (fun a ↦ (a : ℝ)) x y z

@[simp] theorem realValue_add (p q : IntegralPowerCircuit) (x y z : ℝ) :
    (p + q).realValue x y z = p.realValue x y z + q.realValue x y z := rfl

@[simp] theorem realValue_sub (p q : IntegralPowerCircuit) (x y z : ℝ) :
    (p - q).realValue x y z = p.realValue x y z - q.realValue x y z := rfl

@[simp] theorem realValue_mul (p q : IntegralPowerCircuit) (x y z : ℝ) :
    (p * q).realValue x y z = p.realValue x y z * q.realValue x y z := rfl

@[simp] theorem realValue_constant (a : ℤ) (x y z : ℝ) :
    (constant a).realValue x y z = (a : ℝ) := by
  simp [realValue, constant, test]

@[simp] theorem realValue_pow (p : IntegralPowerCircuit) (x y z : ℝ) (n : ℕ) :
    (p ^ n).realValue x y z = p.realValue x y z ^ n := by
  induction n with
  | zero =>
    change (constant 1).realValue x y z = _
    simp
  | succ n ih =>
    change ((p ^ n) * p).realValue x y z = _
    rw [realValue_mul, ih, pow_succ]

@[simp] theorem realValue_coordinate_first (x y z : ℝ) :
    (coordinate .first).realValue x y z = x := by
  simp [realValue, coordinate, test, Axis.set]

@[simp] theorem realValue_coordinate_second (x y z : ℝ) :
    (coordinate .second).realValue x y z = y := by
  simp [realValue, coordinate, test, Axis.set]

@[simp] theorem realValue_coordinate_third (x y z : ℝ) :
    (coordinate .third).realValue x y z = z := by
  simp [realValue, coordinate, test, Axis.set]

/-- The numerator of each integral rational coefficient is the
exact coefficient used by the original real polynomial. -/
theorem realValue_ofPowerBasis (p : PowerBasis)
    (h : ∀ a ∈ p.terms, a.coeff.den = 1) (x y z : ℝ) :
    (ofPowerBasis p).realValue x y z = p.eval x y z := by
  unfold realValue ofPowerBasis test PowerBasis.eval weighted
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hc : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
    exact_mod_cast Rat.coe_int_num_of_den_eq_one (h a ha)
  simp only [Function.comp_def, PowerBasis.power, hc, mul_assoc]

end IntegralPowerCircuit

end SPR.N7.EndpointCertificate
