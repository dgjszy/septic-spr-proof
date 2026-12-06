import SPR.N7.EndpointCertificate.MidpointDyadicFirst
import SPR.N7.EndpointCertificate.BernsteinDyadicTactics

/-!
# Exact integer midpoint leaves using cached coordinate tables

Each finite coordinate transform is computed only once.
Every equality and sign of the proposed data is checked by the kernel.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 13 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf13 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second false
    |>.half .first false).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 1).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 14 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf14 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second false
    |>.half .first false).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 3).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 15 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf15 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second false
    |>.half .first true).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 0).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 16 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf16 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second true).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 3).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 17 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf17 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second true).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 3).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 18 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf18 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second true).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 3).trim.terms = true := by
  verify_cached_dyadic_cube

end SPR.N7.EndpointCertificate
