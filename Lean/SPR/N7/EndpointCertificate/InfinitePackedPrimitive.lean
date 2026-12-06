import SPR.N7.EndpointCertificate.InfiniteSquarePrimitiveFactors
import SPR.N7.EndpointCertificate.IntegerPowerReadouts
import SPR.N7.InfiniteSquareSignPolynomials

/-!
# Exact integer expansion of the eight primitive price comparisons

The fixed radix computation is checked using the same two polynomial
circuits whose real values occur in the actual price readout.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

/-- Left polynomial circuit of one exact primitive identity. -/
def infinitePackedLeft (i : Fin 8) : IntegralPowerCircuit :=
  infiniteSquareCubeSigns constant (coordinate .first) (coordinate .second) (coordinate .third) i

/-- Right polynomial circuit of the same identity. -/
def infinitePackedRight (i : Fin 8) : IntegralPowerCircuit :=
  infinitePrimitiveFactor constant (coordinate .first) (coordinate .second) (coordinate .third) i *
    ofPowerBasis (infinitePrimitive i)

/-- One conservative base exceeds all eight exact coefficient budgets. -/
def infinitePackedBase : ℤ := 2 ^ 120

/-- The exact bounds required for the common integral decoding. -/
def infinitePackedBounds (i : Fin 8) : Prop :=
  let p := infinitePackedLeft i
  let q := infinitePackedRight i
  p.budget + q.budget < infinitePackedBase ∧
    (p.degree.1 < 64 ∧ p.degree.2.1 < 64) ∧ (q.degree.1 < 64 ∧ q.degree.2.1 < 64)

/-- The particular signed integer equality checked for each comparison. -/
def infinitePackedEquality (i : Fin 8) : Prop :=
  let B := infinitePackedBase
  (infinitePackedLeft i).test id B (B ^ 64) (B ^ 4096) =
    (infinitePackedRight i).test id B (B ^ 64) (B ^ 4096)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The right and left coefficient budgets fit the common integer encoding. -/
theorem infinitePacked_bounds (i : Fin 8) : infinitePackedBounds i := by
  fin_cases i <;> unfold infinitePackedBounds <;> dsimp only <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
/-- The eight identities are verified solely by exact integer computation. -/
theorem infinitePacked_equality (i : Fin 8) : infinitePackedEquality i := by
  fin_cases i <;> unfold infinitePackedEquality <;> dsimp only <;> decide +kernel

set_option maxRecDepth 10000 in
/-- The original fixed coefficients are all integers. -/
theorem infinitePacked_coeff_integral (i : Fin 8) :
    ∀ a ∈ (infinitePrimitive i).terms, a.coeff.den = 1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- The eight real evaluations are expanded with the same named circuit operations.
/-- The actual price sign and its primitive polynomial share exactly the
displayed positive factor on the real cube. -/
theorem infinitePacked_eval (i : Fin 8) (k h y : ℝ) :
    infiniteSquareCubeSigns (fun n : ℤ ↦ (n : ℝ)) k h y i =
      infinitePrimitiveFactor (fun n : ℤ ↦ (n : ℝ)) k h y i *
        (infinitePrimitive i).eval k h y := by
  obtain ⟨hb, hl, hr⟩ := infinitePacked_bounds i
  have he := IntegralPowerCircuit.test_eq_of_base
    (by decide : 0 < infinitePackedBase) hb hl hr (infinitePacked_equality i) k h y
  change (infinitePackedLeft i).realValue k h y =
    (infinitePackedRight i).realValue k h y at he
  rw [infinitePackedRight, realValue_mul,
    realValue_ofPowerBasis _ (infinitePacked_coeff_integral i)] at he
  fin_cases i <;>
    simpa only [infinitePackedLeft, infiniteSquareCubeSigns, infiniteSquareCubeDenominators,
      infinitePrimitiveFactor, infinitePrimitiveContent, infinitePrimitiveFactors,
      realValue_mul, realValue_add, realValue_sub, realValue_pow, realValue_constant,
      realValue_coordinate_first, realValue_coordinate_second, realValue_coordinate_third] using he

end SPR.N7.EndpointCertificate
