import SPR.N7.EndpointAssembly
import SPR.N7.LastWordZeroConstantExclusions
import SPR.N7.DirectLastSmallProductExclusion
import SPR.N7.EndpointCertificate.ZeroWidthPackedVerified
import SPR.N7.EndpointCertificate.InfinitePackedVerified

/-!
# Robust SPR synthesis for seventh-order interval polynomial families

Every strictly Hurwitz real monic seventh-order independent closed coefficient box,
including degenerate intervals, admits a single real numerator of exact degree seven
that is strictly positive real for all members of the box at every real frequency.

The exact proposition `SPR.N7.RobustSPRStatement` (`SPR.General.P 7`) is proved by
`SPR.N7.robustSPR`. See `Lean/SPR/N7/README.md` for a module-by-module guide.
-/

namespace SPR.N7

/-- The two original last words are the only endpoint exclusions
needed for the unrestricted septic interval-box theorem. -/
theorem robustSPR_of_last_word_exclusions
    (horigin : OriginLastWordExclusion) (hdirect : DirectLastWordExclusion) :
    RobustSPRStatement :=
  robustSPR_of_endpoint_exclusions EndpointCertificate.zeroConstantSquareExclusion
    EndpointCertificate.infiniteSquare_limit_exclusion horigin hdirect

/-- A single positive-constant face of the actual infinity-end word
suffices for the unrestricted septic interval-box theorem. The zero-end
word and the degenerate constant-width face are already excluded. -/
theorem robustSPR_of_direct_positive_constant_exclusion
    (h : DirectLastPositiveConstantExclusion) : RobustSPRStatement :=
  robustSPR_of_last_word_exclusions originLastWordExclusion
    (directLastWordExclusion_of_positive_constant h)

/-- The unrestricted septic theorem reduces to the genuine positive-constant
infinity-end chart whose first two pole parameters have product below
thirteen halves. -/
theorem robustSPR_of_direct_small_product_exclusion
    (h : DirectLastSmallProductExclusion) : RobustSPRStatement :=
  robustSPR_of_direct_positive_constant_exclusion
    (directLastPositiveConstantExclusion_of_small_product h)

/-- Every strictly Hurwitz real monic septic independent closed coefficient
box, including degenerate intervals, admits a single exact-degree-seven
numerator that is strictly positive real for all members at every real
frequency. -/
theorem robustSPR : RobustSPRStatement :=
  robustSPR_of_direct_small_product_exclusion directLastSmallProductExclusion

end SPR.N7
