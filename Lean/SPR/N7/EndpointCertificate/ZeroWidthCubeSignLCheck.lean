import SPR.N7.EndpointCertificate.ZeroPriceSignDataL
import SPR.N7.EndpointCertificate.ZeroPriceCubeDataL
import SPR.N7.EndpointCertificate.PowerBasisCheckedIdentity
import SPR.N7.EndpointCertificate.ZeroWidthCubeSubstitution

/-!
# The exact substitution for the determinant comparison

The fixed cube coefficients come from clearing the two
price denominators and removing the positive cubic factor.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 5000 in
/-- The original determinant sign polynomial and its fixed sparse list agree. -/
theorem zeroPriceSignL_eval (a d m : ℝ) : zeroPriceSignL.eval a d m = zeroWidthSignL a d m := by
  simp only [zeroPriceSignL, PowerBasis.eval, weighted_cons, weighted_nil, PowerBasis.power,
    zeroWidthSignL]
  norm_num
  ring

set_option maxHeartbeats 0 in
-- The exact stages expand the two cleared integer expressions.
set_option maxRecDepth 20000 in
/-- The static determinant cube data have the verified positive factor. -/
theorem zeroPriceCubeL_exact :
    (clearPower (priceCubeX ^ 2) priceCubeD priceCubeM 4 3 zeroPriceSignL.terms).trim =
      ((1 + priceCubeX) ^ 3 * zeroPriceCubeL).trim := by
  dsimp only [zeroPriceSignL, clearPower, clearPowerTerm]
  verify_sparse_identity

end SPR.N7.EndpointCertificate
