import SPR.N7.EndpointCertificate.ZeroWidthLowerRightFirstDeterminantData
import SPR.N7.EndpointCertificate.ZeroWidthLowerRightFirstAffineConstantData
import SPR.N7.EndpointCertificate.ZeroWidthLowerRightFirstHalfDistanceData
import SPR.N7.EndpointCertificate.ZeroWidthLeafTactic
import SPR.N7.EndpointCertificate.ZeroWidthChartAtomIdentity

/-!
# Exact zero-constant chart checks for LowerRightFirst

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
theorem zeroWidthChartLowerRightFirstDeterminant_represented :
    (ZeroWidthComparison.determinant).represented .lowerRightFirst zeroWidthChartLowerRightFirstDeterminant := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed affineConstant data represent the actual comparison on this chart. -/
theorem zeroWidthChartLowerRightFirstAffineConstant_represented :
    (ZeroWidthComparison.affineConstant).represented .lowerRightFirst zeroWidthChartLowerRightFirstAffineConstant := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed halfDistance data represent the actual comparison on this chart. -/
theorem zeroWidthChartLowerRightFirstHalfDistance_represented :
    (ZeroWidthComparison.halfDistance).represented .lowerRightFirst zeroWidthChartLowerRightFirstHalfDistance := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual affineConstant chart pair passes all its finite tests. -/
theorem zeroWidthLowerRightFirstAffineConstant_packed :
    (zeroWidthChartTree (ZeroWidthPair.affineConstant) .lowerRightFirst).OnLeaves
      (ZeroWidthPackedLeafProof .lowerRightFirst (zeroWidthChartDegree .lowerRightFirst) zeroWidthChartLowerRightFirstDeterminant zeroWidthChartLowerRightFirstAffineConstant)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact ⟨(by verify_zero_width_leaf), ⟨(by verify_zero_width_leaf), (by verify_zero_width_leaf)⟩⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual halfDistance chart pair passes all its finite tests. -/
theorem zeroWidthLowerRightFirstHalfDistance_packed :
    (zeroWidthChartTree (ZeroWidthPair.halfDistance) .lowerRightFirst).OnLeaves
      (ZeroWidthPackedLeafProof .lowerRightFirst (zeroWidthChartDegree .lowerRightFirst) zeroWidthChartLowerRightFirstDeterminant zeroWidthChartLowerRightFirstHalfDistance)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact ⟨⟨(by verify_zero_width_leaf), (by verify_zero_width_leaf)⟩, ⟨⟨(by verify_zero_width_leaf), ⟨(by verify_zero_width_leaf), ⟨(by verify_zero_width_leaf), ⟨(by verify_zero_width_leaf), (by verify_zero_width_leaf)⟩⟩⟩⟩, (by verify_zero_width_leaf)⟩⟩

end SPR.N7.EndpointCertificate
