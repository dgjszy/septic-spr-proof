import SPR.N7.EndpointCertificate.ZeroWidthUpperLeftDeterminantData
import SPR.N7.EndpointCertificate.ZeroWidthUpperLeftHalfDistanceData
import SPR.N7.EndpointCertificate.ZeroWidthLeafTactic
import SPR.N7.EndpointCertificate.ZeroWidthChartAtomIdentity
import SPR.N7.EndpointCertificate.ZeroWidthUpperLeftVerified

/-!
# Exact zero-constant chart checks for UpperLeft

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
theorem zeroWidthChartUpperLeftDeterminant_represented :
    (ZeroWidthComparison.determinant).represented .upperLeft zeroWidthChartUpperLeftDeterminant := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

/-- The strictly negative affine comparison has the exact physical chart scale. -/
theorem zeroWidthChartUpperLeftAffineConstant_represented :
    ZeroWidthComparison.affineConstant.represented .upperLeft upperLeftAffineComparison := by
  intro x y z
  simpa only [ZeroWidthComparison.removed, pow_zero, one_mul] using
    upperLeftAffineComparison_eval x y z

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The exact arithmetic test uses the fixed integer coefficient table above.
/-- The fixed halfDistance data represent the actual comparison on this chart. -/
theorem zeroWidthChartUpperLeftHalfDistance_represented :
    (ZeroWidthComparison.halfDistance).represented .upperLeft zeroWidthChartUpperLeftHalfDistance := by
  apply ZeroWidthComparison.represented_of_packed (B := 2 ^ 256) <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual affineConstant chart pair passes all its finite tests. -/
theorem zeroWidthUpperLeftAffineConstant_packed :
    (zeroWidthChartTree (ZeroWidthPair.affineConstant) .upperLeft).OnLeaves
      (ZeroWidthPackedLeafProof .upperLeft (zeroWidthChartDegree .upperLeft) zeroWidthChartUpperLeftDeterminant upperLeftAffineComparison)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact (by verify_zero_width_leaf)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The leaves are exactly those of the fixed dyadic cover.
/-- The actual halfDistance chart pair passes all its finite tests. -/
theorem zeroWidthUpperLeftHalfDistance_packed :
    (zeroWidthChartTree (ZeroWidthPair.halfDistance) .upperLeft).OnLeaves
      (ZeroWidthPackedLeafProof .upperLeft (zeroWidthChartDegree .upperLeft) zeroWidthChartUpperLeftDeterminant zeroWidthChartUpperLeftHalfDistance)
        DyadicCube.unit := by
  simp only [zeroWidthChartTree, CubeTree.OnLeaves]
  exact (by verify_zero_width_leaf)

end SPR.N7.EndpointCertificate
