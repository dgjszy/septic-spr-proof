import SPR.N7.EndpointCertificate.DirectEndPrice
import SPR.N7.EndpointCertificate.DirectEndRawData
import SPR.N7.EndpointCertificate.DirectEndCubeData

/-!
# Exact original and cube power coefficients for the direct price

The two packed integer equalities check the factorized expression
and the substitution `c = 13u/15`. Every ordinary power and every
integer multiplier is contained in Lean source.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

private def rawCircuit : IntegralPowerCircuit :=
  directEndPrice constant (coordinate .first) (coordinate .second) (coordinate .third)

private def rawData : IntegralPowerCircuit := ofPowerBasis directEndRawPower

private def cubeTerm (a : Term) : IntegralPowerCircuit :=
  constant a.coeff.num *
    (constant 15 ^ (12 - a.index.1) * (constant 13 * coordinate .first) ^ a.index.1) *
    (coordinate .second) ^ a.index.2.1 * (coordinate .third) ^ a.index.2.2

private def cubeCircuit : List Term → IntegralPowerCircuit
  | [] => constant 0
  | a :: p => cubeTerm a + cubeCircuit p

private def cubeData : IntegralPowerCircuit := ofPowerBasis directEndCubePower

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The fixed circuit and all 959 ordinary coefficients are compared at the same integer base.
private theorem raw_eval (x k H : ℝ) :
    directEndRawPower.eval x k H = directEndPrice (fun z : ℤ ↦ (z : ℝ)) x k H := by
  have he := test_eq_of_base (p := rawCircuit) (q := rawData) (B := 2 ^ 128)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) x k H
  have hZ : ∀ a ∈ directEndRawPower.terms, a.coeff.den = 1 := by decide +kernel
  change rawCircuit.realValue x k H = rawData.realValue x k H at he
  rw [rawData, realValue_ofPowerBasis _ hZ] at he
  rw [← he]
  simp [rawCircuit, directEndPrice]

private theorem cube_eval (p : List Term) (hZ : ∀ a ∈ p, a.coeff.den = 1)
    (hdeg : ∀ a ∈ p, a.index.1 ≤ 12) (x k H : ℝ) :
    (cubeCircuit p).realValue x k H =
      (15 : ℝ) ^ 12 * weighted (PowerBasis.power (13 * x / 15) k H) p := by
  induction p with
  | nil => simp [cubeCircuit, weighted]
  | cons a p ih =>
    have ha : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (hZ a List.mem_cons_self)
    have hdeg' := hdeg a List.mem_cons_self
    have hpow : (15 : ℝ) ^ (12 - a.index.1) * (13 * x) ^ a.index.1 =
        (15 : ℝ) ^ 12 * (13 * x / 15) ^ a.index.1 := by
      conv_lhs => rw [show 13 * x = 15 * (13 * x / 15) by ring]
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hdeg']
    simp only [cubeCircuit, cubeTerm, realValue_add, realValue_mul, realValue_constant,
      realValue_pow, realValue_coordinate_first, realValue_coordinate_second,
      realValue_coordinate_third, Int.cast_ofNat, ha, hpow, weighted_cons, PowerBasis.power]
    rw [ih (fun a ha ↦ hZ a (List.mem_cons_of_mem _ ha))
      (fun a ha ↦ hdeg a (List.mem_cons_of_mem _ ha))]
    ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The second integer comparison checks the cube substitution coefficientwise.
/-- The fixed price on the cube denotes the exact original real expression. -/
theorem directEndCubePower_eval (x k H : ℝ) :
    directEndCubePower.eval x k H =
      (15 : ℝ) ^ 12 * directEndPrice (fun z : ℤ ↦ (z : ℝ)) (13 * x / 15) k H := by
  have he := test_eq_of_base (p := cubeCircuit directEndRawPower.terms)
    (q := cubeData) (B := 2 ^ 256)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) x k H
  have hZ : ∀ a ∈ directEndRawPower.terms, a.coeff.den = 1 := by decide +kernel
  have hdeg : ∀ a ∈ directEndRawPower.terms, a.index.1 ≤ 12 := by decide +kernel
  have hP : ∀ a ∈ directEndCubePower.terms, a.coeff.den = 1 := by decide +kernel
  change (cubeCircuit directEndRawPower.terms).realValue x k H = cubeData.realValue x k H at he
  rw [cubeData, realValue_ofPowerBasis _ hP, cube_eval _ hZ hdeg] at he
  change (15 : ℝ) ^ 12 * directEndRawPower.eval (13 * x / 15) k H = _ at he
  rw [raw_eval] at he
  exact he.symm

end SPR.N7.EndpointCertificate
