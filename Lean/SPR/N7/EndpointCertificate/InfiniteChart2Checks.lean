import SPR.N7.EndpointCertificate.InfiniteChart2Data
import SPR.N7.EndpointCertificate.InfinitePackedLeafTactic

/-!
# Exact certificate on maximum-coordinate chart 2

Each ordinary table retains its corresponding physical price.
The integer mask is checked on every leaf of the same chart.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price0_represented :
    InfiniteChartRepresented 2 0 infiniteChart2Price0 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price1_represented :
    InfiniteChartRepresented 2 1 infiniteChart2Price1 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price2_represented :
    InfiniteChartRepresented 2 2 infiniteChart2Price2 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price3_represented :
    InfiniteChartRepresented 2 3 infiniteChart2Price3 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price4_represented :
    InfiniteChartRepresented 2 4 infiniteChart2Price4 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price5_represented :
    InfiniteChartRepresented 2 5 infiniteChart2Price5 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price6_represented :
    InfiniteChartRepresented 2 6 infiniteChart2Price6 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- This exact integer identity compares with the original radial substitution.
/-- The fixed chart coefficients represent the original comparison. -/
theorem infiniteChart2Price7_represented :
    InfiniteChartRepresented 2 7 infiniteChart2Price7 := by
  apply infiniteChart_represented_of_packed (B := 2 ^ 160) <;> decide +kernel


/-- All eight fixed ordinary comparisons on the same maximum chart. -/
def infiniteChart2Table : Fin 8 → PowerBasis
  | 0 => infiniteChart2Price0
  | 1 => infiniteChart2Price1
  | 2 => infiniteChart2Price2
  | 3 => infiniteChart2Price3
  | 4 => infiniteChart2Price4
  | 5 => infiniteChart2Price5
  | 6 => infiniteChart2Price6
  | 7 => infiniteChart2Price7

/-- Every comparison keeps its original physical price reading. -/
theorem infiniteChart2Table_represented (i : Fin 8) :
    InfiniteChartRepresented 2 i (infiniteChart2Table i) := by
  fin_cases i
  · exact infiniteChart2Price0_represented
  · exact infiniteChart2Price1_represented
  · exact infiniteChart2Price2_represented
  · exact infiniteChart2Price3_represented
  · exact infiniteChart2Price4_represented
  · exact infiniteChart2Price5_represented
  · exact infiniteChart2Price6_represented
  · exact infiniteChart2Price7_represented

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The exact signed mask and relative midpoint tests use the fixed leaf data.
/-- Every actual leaf of this maximum chart passes its exact certificate. -/
theorem infiniteChart2Table_leaves :
    (infiniteChartTree 2).OnLeaves
      (InfinitePackedLeafProof (infiniteChartDegree 2) infiniteChart2Table) DyadicCube.unit := by
  simp only [infiniteChartTree, CubeTree.OnLeaves]
  repeat' apply And.intro
  all_goals verify_infinite_leaf

end SPR.N7.EndpointCertificate
