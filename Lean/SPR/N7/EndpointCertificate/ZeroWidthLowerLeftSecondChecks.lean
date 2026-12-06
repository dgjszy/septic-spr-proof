import SPR.N7.EndpointCertificate.ZeroWidthLowerLeftSecondDeterminantData
import SPR.N7.EndpointCertificate.ZeroWidthLowerLeftSecondAffineConstantData
import SPR.N7.EndpointCertificate.ZeroWidthLowerLeftSecondHalfDistanceData
import SPR.N7.EndpointCertificate.ZeroWidthLeafTactic
import SPR.N7.EndpointCertificate.ZeroWidthChartAtomIdentity

/-!
# Exact zero-constant chart checks for LowerLeftSecond

The input comparisons are represented exactly on this physical chart.
Both alternatives then use the exact checked integer control masks
on every part of the fixed closed dyadic cover.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed determinant data represent the actual comparison on this chart. -/
theorem zeroWidthChartLowerLeftSecondDeterminant_represented :
    (ZeroWidthComparison.determinant).represented .lowerLeftSecond zeroWidthChartLowerLeftSecondDeterminant := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed affineConstant data represent the actual comparison on this chart. -/
theorem zeroWidthChartLowerLeftSecondAffineConstant_represented :
    (ZeroWidthComparison.affineConstant).represented .lowerLeftSecond zeroWidthChartLowerLeftSecondAffineConstant := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed halfDistance data represent the actual comparison on this chart. -/
theorem zeroWidthChartLowerLeftSecondHalfDistance_represented :
    (ZeroWidthComparison.halfDistance).represented .lowerLeftSecond zeroWidthChartLowerLeftSecondHalfDistance := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual affineConstant chart pair passes all its finite tests. -/
theorem zeroWidthLowerLeftSecondAffineConstant_packed :
    (zeroWidthChartTree (ZeroWidthPair.affineConstant) .lowerLeftSecond).OnLeaves
      (ZeroWidthPackedLeafProof .lowerLeftSecond (zeroWidthChartDegree .lowerLeftSecond) zeroWidthChartLowerLeftSecondDeterminant zeroWidthChartLowerLeftSecondAffineConstant)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact (by verify_zero_width_leaf)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual halfDistance chart pair passes all its finite tests. -/
theorem zeroWidthLowerLeftSecondHalfDistance_packed :
    (zeroWidthChartTree (ZeroWidthPair.halfDistance) .lowerLeftSecond).OnLeaves
      (ZeroWidthPackedLeafProof .lowerLeftSecond (zeroWidthChartDegree .lowerLeftSecond) zeroWidthChartLowerLeftSecondDeterminant zeroWidthChartLowerLeftSecondHalfDistance)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact (by verify_zero_width_leaf)

end SPR.N7.EndpointCertificate
