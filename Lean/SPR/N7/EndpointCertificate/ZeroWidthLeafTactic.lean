import SPR.N7.EndpointCertificate.ZeroWidthPackedLeafProof

/-!
# Kernel evaluation of the closed leaf obligations

Each numerical hypothesis is discharged by kernel reduction.
The face calculation is performed only for a relevant relative face.
-/

namespace SPR.N7.EndpointCertificate

/-- Check each of the fixed integer tests of a dyadic leaf. -/
macro "verify_zero_width_leaf" : tactic =>
  `(tactic| (
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro f hf
    rcases f with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> revert hf <;> decide +kernel))

end SPR.N7.EndpointCertificate
