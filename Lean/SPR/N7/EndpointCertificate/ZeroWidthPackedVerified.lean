import SPR.N7.EndpointCertificate.ZeroWidthLowerLeftFirstChecks
import SPR.N7.EndpointCertificate.ZeroWidthLowerLeftSecondChecks
import SPR.N7.EndpointCertificate.ZeroWidthUpperLeftChecks
import SPR.N7.EndpointCertificate.ZeroWidthLowerRightFirstChecks
import SPR.N7.EndpointCertificate.ZeroWidthLowerRightSecondChecks
import SPR.N7.EndpointCertificate.ZeroWidthUpperRightFirstChecks
import SPR.N7.EndpointCertificate.ZeroWidthUpperRightSecondChecks
import SPR.N7.EndpointCertificate.ZeroWidthPackedClosure

/-!
# Complete certificate for the shared zero-constant square branch

The seven local charts and all dyadic leaves use exact integer
representatives of the three original prices. Both alternatives
preserve the original strict physical amplitude window.
-/

namespace SPR.N7.EndpointCertificate

/-- The seven actual chart domains pass both complete leaf tests. -/
theorem zeroWidth_packed_charts_checked (o : ZeroWidthPair) (c : ZeroPriceChart) :
    ZeroWidthPackedChartChecked o c := by
  cases c <;> cases o
  · exact ⟨_, _, zeroWidthChartLowerLeftFirstDeterminant_represented,
      zeroWidthChartLowerLeftFirstAffineConstant_represented, zeroWidthLowerLeftFirstAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartLowerLeftFirstDeterminant_represented,
      zeroWidthChartLowerLeftFirstHalfDistance_represented, zeroWidthLowerLeftFirstHalfDistance_packed⟩
  · exact ⟨_, _, zeroWidthChartLowerLeftSecondDeterminant_represented,
      zeroWidthChartLowerLeftSecondAffineConstant_represented, zeroWidthLowerLeftSecondAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartLowerLeftSecondDeterminant_represented,
      zeroWidthChartLowerLeftSecondHalfDistance_represented, zeroWidthLowerLeftSecondHalfDistance_packed⟩
  · exact ⟨_, _, zeroWidthChartUpperLeftDeterminant_represented,
      zeroWidthChartUpperLeftAffineConstant_represented, zeroWidthUpperLeftAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartUpperLeftDeterminant_represented,
      zeroWidthChartUpperLeftHalfDistance_represented, zeroWidthUpperLeftHalfDistance_packed⟩
  · exact ⟨_, _, zeroWidthChartLowerRightFirstDeterminant_represented,
      zeroWidthChartLowerRightFirstAffineConstant_represented, zeroWidthLowerRightFirstAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartLowerRightFirstDeterminant_represented,
      zeroWidthChartLowerRightFirstHalfDistance_represented, zeroWidthLowerRightFirstHalfDistance_packed⟩
  · exact ⟨_, _, zeroWidthChartLowerRightSecondDeterminant_represented,
      zeroWidthChartLowerRightSecondAffineConstant_represented, zeroWidthLowerRightSecondAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartLowerRightSecondDeterminant_represented,
      zeroWidthChartLowerRightSecondHalfDistance_represented, zeroWidthLowerRightSecondHalfDistance_packed⟩
  · exact ⟨_, _, zeroWidthChartUpperRightFirstDeterminant_represented,
      zeroWidthChartUpperRightFirstAffineConstant_represented, zeroWidthUpperRightFirstAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartUpperRightFirstDeterminant_represented,
      zeroWidthChartUpperRightFirstHalfDistance_represented, zeroWidthUpperRightFirstHalfDistance_packed⟩
  · exact ⟨_, _, zeroWidthChartUpperRightSecondDeterminant_represented,
      zeroWidthChartUpperRightSecondAffineConstant_represented, zeroWidthUpperRightSecondAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartUpperRightSecondDeterminant_represented,
      zeroWidthChartUpperRightSecondHalfDistance_represented, zeroWidthUpperRightSecondHalfDistance_packed⟩

/-- The actual lower square chart cannot have zero ordinary constant width. -/
theorem zeroConstantSquareExclusion : ZeroConstantSquareExclusion :=
  zeroWidth_exclusion_of_packed_charts zeroWidth_packed_charts_checked

end SPR.N7.EndpointCertificate
