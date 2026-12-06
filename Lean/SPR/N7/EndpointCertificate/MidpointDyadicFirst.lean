import SPR.N7.EndpointCertificate.BernsteinDyadicCheck
import SPR.N7.EndpointCertificate.MidpointIntegerComparisons

/-!
# Degree, integrality and the first midpoint leaf

The coefficient data pass exact finite checks. The same
integer test is used in the remaining fixed leaf modules.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 12000 in
/-- The bidegree is checked against all terms of each fixed polynomial. -/
theorem midpointInteger_degree (i : Fin 5) :
    degreesFit (midpointIntegerComparisons i) 20 10 0 = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 12000 in
/-- Every retained term has denominator one, including the two combinations. -/
theorem midpointInteger_integral (i : Fin 5) :
    integerPowerBasis (midpointIntegerComparisons i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- All coefficients on the first actual leaf pass the exact integer test. -/
theorem midpointDyadic_firstLeaf :
    checkDyadicCube (DyadicCube.unit.half .first false) midpointDegrees
      (midpointIntegerComparisons 2).trim.terms = true := by
  decide +kernel

end SPR.N7.EndpointCertificate
