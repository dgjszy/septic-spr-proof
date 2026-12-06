import SPR.N7.EndpointCertificate.InfiniteChart0Data
import SPR.N7.EndpointCertificate.InfinitePackedLeafTactic

/-!
# Exact certificate on maximum-coordinate chart 0

Each ordinary table retains its corresponding physical price.
The integer mask is checked on every leaf of the same chart.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price0_represented :
    InfiniteChartRepresented 0 0 infiniteChart0Price0 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price1_represented :
    InfiniteChartRepresented 0 1 infiniteChart0Price1 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price2_represented :
    InfiniteChartRepresented 0 2 infiniteChart0Price2 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price3_represented :
    InfiniteChartRepresented 0 3 infiniteChart0Price3 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price4_represented :
    InfiniteChartRepresented 0 4 infiniteChart0Price4 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price5_represented :
    InfiniteChartRepresented 0 5 infiniteChart0Price5 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price6_represented :
    InfiniteChartRepresented 0 6 infiniteChart0Price6 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart0Price7_represented :
    InfiniteChartRepresented 0 7 infiniteChart0Price7 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel


/-- All eight fixed ordinary comparisons on the same maximum chart. -/
def infiniteChart0Table : Fin 8 → PowerBasis
  | 0 => infiniteChart0Price0
  | 1 => infiniteChart0Price1
  | 2 => infiniteChart0Price2
  | 3 => infiniteChart0Price3
  | 4 => infiniteChart0Price4
  | 5 => infiniteChart0Price5
  | 6 => infiniteChart0Price6
  | 7 => infiniteChart0Price7

/-- Every comparison keeps its original physical price reading. -/
theorem infiniteChart0Table_represented (i : Fin 8) :
    InfiniteChartRepresented 0 i (infiniteChart0Table i) := by
  fin_cases i
  · exact infiniteChart0Price0_represented
  · exact infiniteChart0Price1_represented
  · exact infiniteChart0Price2_represented
  · exact infiniteChart0Price3_represented
  · exact infiniteChart0Price4_represented
  · exact infiniteChart0Price5_represented
  · exact infiniteChart0Price6_represented
  · exact infiniteChart0Price7_represented

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The exact signed mask and relative midpoint tests use the fixed leaf data.
/-- Every actual leaf of this maximum chart passes its exact certificate. -/
theorem infiniteChart0Table_leaves :
    (infiniteChartTree 0).OnLeaves
      (InfinitePackedLeafProof (infiniteChartDegree 0) infiniteChart0Table) DyadicCube.unit := by
  simp only [infiniteChartTree, CubeTree.OnLeaves]
  repeat' apply And.intro
  all_goals verify_infinite_leaf

end SPR.N7.EndpointCertificate
