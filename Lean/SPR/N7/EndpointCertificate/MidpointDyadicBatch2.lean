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
/-- Exact sign verification at leaf 7 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf7 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first false).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 1).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 8 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf8 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first true).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 4).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 9 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf9 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second true
    |>.half .first false).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 1).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 10 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf10 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second false
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second true
    |>.half .first true).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 4).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 11 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf11 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first false).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 1).trim.terms = true := by
  verify_cached_dyadic_cube

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The integer controls of the fixed leaf are evaluated in short stages.
/-- Exact sign verification at leaf 12 of the fixed midpoint partition. -/
theorem midpointDyadic_leaf12 :
    checkCachedDyadicCube ((DyadicCube.unit
    |>.half .first true
    |>.half .second true
    |>.half .first true
    |>.half .second false
    |>.half .first false).tables midpointDegrees) midpointDegrees
      (midpointIntegerComparisons 1).trim.terms = true := by
  verify_cached_dyadic_cube

end SPR.N7.EndpointCertificate
