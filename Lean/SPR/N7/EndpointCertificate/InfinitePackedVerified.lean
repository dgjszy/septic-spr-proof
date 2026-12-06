import SPR.N7.EndpointCertificate.InfinitePackedClosure
import SPR.N7.EndpointCertificate.InfiniteChart0Checks
import SPR.N7.EndpointCertificate.InfiniteChart1Checks
import SPR.N7.EndpointCertificate.InfiniteChart2Checks

/-!
# Complete certificate for the shared infinite-exterior branch

Each finite chart uses its own eight exact corresponding prices.
Their closed dyadic covers retain every physical point, including
ties in the radial maximum, and reject the actual price vector.
-/

namespace SPR.N7.EndpointCertificate

/-- Each of the three maximum-coordinate charts passes its full certificate. -/
theorem infiniteSquare_packed_charts_checked (c : Fin 3) : InfinitePackedChartChecked c := by
  fin_cases c
  · exact ⟨infiniteChart0Table, infiniteChart0Table_represented, infiniteChart0Table_leaves⟩
  · exact ⟨infiniteChart1Table, infiniteChart1Table_represented, infiniteChart1Table_leaves⟩
  · exact ⟨infiniteChart2Table, infiniteChart2Table_represented, infiniteChart2Table_leaves⟩

/-- The actual infinite-exterior square branch cannot occur in a septic first-loss box. -/
theorem infiniteSquare_limit_exclusion : InfiniteSquareLimitExclusion :=
  infiniteSquare_limit_exclusion_of_chart_checks infiniteSquare_packed_charts_checked

end SPR.N7.EndpointCertificate
