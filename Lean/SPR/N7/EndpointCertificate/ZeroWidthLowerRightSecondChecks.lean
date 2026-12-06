import SPR.N7.EndpointCertificate.ZeroWidthLowerRightSecondDeterminantData
import SPR.N7.EndpointCertificate.ZeroWidthLowerRightSecondAffineConstantData
import SPR.N7.EndpointCertificate.ZeroWidthLowerRightSecondHalfDistanceData
import SPR.N7.EndpointCertificate.ZeroWidthLeafTactic
import SPR.N7.EndpointCertificate.ZeroWidthChartAtomIdentity

/-!
# Exact zero-constant chart checks for LowerRightSecond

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
theorem zeroWidthChartLowerRightSecondDeterminant_represented :
    (ZeroWidthComparison.determinant).represented .lowerRightSecond zeroWidthChartLowerRightSecondDeterminant := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed affineConstant data represent the actual comparison on this chart. -/
theorem zeroWidthChartLowerRightSecondAffineConstant_represented :
    (ZeroWidthComparison.affineConstant).represented .lowerRightSecond zeroWidthChartLowerRightSecondAffineConstant := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed halfDistance data represent the actual comparison on this chart. -/
theorem zeroWidthChartLowerRightSecondHalfDistance_represented :
    (ZeroWidthComparison.halfDistance).represented .lowerRightSecond zeroWidthChartLowerRightSecondHalfDistance := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual affineConstant chart pair passes all its finite tests. -/
theorem zeroWidthLowerRightSecondAffineConstant_packed :
    (zeroWidthChartTree (ZeroWidthPair.affineConstant) .lowerRightSecond).OnLeaves
      (ZeroWidthPackedLeafProof .lowerRightSecond (zeroWidthChartDegree .lowerRightSecond) zeroWidthChartLowerRightSecondDeterminant zeroWidthChartLowerRightSecondAffineConstant)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact (by verify_zero_width_leaf)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual halfDistance chart pair passes all its finite tests. -/
theorem zeroWidthLowerRightSecondHalfDistance_packed :
    (zeroWidthChartTree (ZeroWidthPair.halfDistance) .lowerRightSecond).OnLeaves
      (ZeroWidthPackedLeafProof .lowerRightSecond (zeroWidthChartDegree .lowerRightSecond) zeroWidthChartLowerRightSecondDeterminant zeroWidthChartLowerRightSecondHalfDistance)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact (by verify_zero_width_leaf)

end SPR.N7.EndpointCertificate
