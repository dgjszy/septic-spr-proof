import SPR.N7.EndpointCertificate.ZeroPriceSignDataJ
import SPR.N7.EndpointCertificate.ZeroPriceCubeDataJ
import SPR.N7.EndpointCertificate.PowerBasisCheckedIdentity
import SPR.N7.EndpointCertificate.ZeroWidthCubeSubstitution

/-!
# The exact substitution for the affine constant comparison

The fixed cube coefficients come from clearing the two
price denominators and removing the positive common factor.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
/-- The original affine constant sign polynomial and its fixed sparse list agree. -/
theorem zeroPriceSignJ_eval (a d m : ℝ) : zeroPriceSignJ.eval a d m = zeroWidthSignJ a d m := by
  simp only [zeroPriceSignJ, PowerBasis.eval, weighted_cons, weighted_nil, PowerBasis.power,
    zeroWidthSignJ]
  norm_num
  ring

set_option maxHeartbeats 0 in
-- The exact stages expand the two cleared integer expressions.
set_option maxRecDepth 20000 in
/-- The static affine constant cube data have the verified positive factor. -/
theorem zeroPriceCubeJ_exact :
    (clearPower (priceCubeX ^ 2) priceCubeD priceCubeM 4 2 zeroPriceSignJ.terms).trim =
      ((1 + priceCubeX) ^ 2 * zeroPriceCubeJ).trim := by
  dsimp only [zeroPriceSignJ, clearPower, clearPowerTerm]
  verify_sparse_identity

end SPR.N7.EndpointCertificate
