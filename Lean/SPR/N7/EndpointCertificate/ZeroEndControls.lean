import SPR.N7.EndpointCertificate.CertificateTactics
import SPR.N7.EndpointCertificate.ZeroEnd

/-!
# Exact control net for the zero-end complement

The polynomial `A_*` in equation (20) has the stated coordinate
degree bounds. Its control coefficients are nonnegative and those
at the eight corner indices are strictly positive.
-/

namespace SPR.N7.EndpointCertificate

set_option maxHeartbeats 0 in
-- Exact rational arithmetic and the three finite tensor transforms are checked in blocks.
set_option maxRecDepth 40000 in
/-- Exact degree and control-net checks for the polynomial `A_*`. -/
theorem zeroEndComplement_checked :
    degreesFit zeroEndExpansion.1 6 16 5 = true ∧
      positiveCube (controls zeroEndExpansion.1 6 16 5) 6 16 5 = true := by
  dsimp only [zeroEndExpansion, zeroEndCubePolynomials, zeroEndPolynomials]
  verify_bernstein_net

end SPR.N7.EndpointCertificate
