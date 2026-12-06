import SPR.N7.EndpointCertificate.InfiniteChart1Data
import SPR.N7.EndpointCertificate.InfinitePackedLeafTactic

/-!
# Exact certificate on maximum-coordinate chart 1

Each ordinary table retains its corresponding physical price.
The integer mask is checked on every leaf of the same chart.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price0_represented :
    InfiniteChartRepresented 1 0 infiniteChart1Price0 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price1_represented :
    InfiniteChartRepresented 1 1 infiniteChart1Price1 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price2_represented :
    InfiniteChartRepresented 1 2 infiniteChart1Price2 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price3_represented :
    InfiniteChartRepresented 1 3 infiniteChart1Price3 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price4_represented :
    InfiniteChartRepresented 1 4 infiniteChart1Price4 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price5_represented :
    InfiniteChartRepresented 1 5 infiniteChart1Price5 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price6_represented :
    InfiniteChartRepresented 1 6 infiniteChart1Price6 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart1Price7_represented :
    InfiniteChartRepresented 1 7 infiniteChart1Price7 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel


/-- All eight fixed ordinary comparisons on the same maximum chart. -/
def infiniteChart1Table : Fin 8 → PowerBasis
  | 0 => infiniteChart1Price0
  | 1 => infiniteChart1Price1
  | 2 => infiniteChart1Price2
  | 3 => infiniteChart1Price3
  | 4 => infiniteChart1Price4
  | 5 => infiniteChart1Price5
  | 6 => infiniteChart1Price6
  | 7 => infiniteChart1Price7

/-- Every comparison keeps its original physical price reading. -/
theorem infiniteChart1Table_represented (i : Fin 8) :
    InfiniteChartRepresented 1 i (infiniteChart1Table i) := by
  fin_cases i
  · exact infiniteChart1Price0_represented
  · exact infiniteChart1Price1_represented
  · exact infiniteChart1Price2_represented
  · exact infiniteChart1Price3_represented
  · exact infiniteChart1Price4_represented
  · exact infiniteChart1Price5_represented
  · exact infiniteChart1Price6_represented
  · exact infiniteChart1Price7_represented

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The exact signed mask and relative midpoint tests use the fixed leaf data.
/-- Every actual leaf of this maximum chart passes its exact certificate. -/
theorem infiniteChart1Table_leaves :
    (infiniteChartTree 1).OnLeaves
      (InfinitePackedLeafProof (infiniteChartDegree 1) infiniteChart1Table) DyadicCube.unit := by
  simp only [infiniteChartTree, CubeTree.OnLeaves]
  repeat' apply And.intro
  all_goals verify_infinite_leaf

end SPR.N7.EndpointCertificate
