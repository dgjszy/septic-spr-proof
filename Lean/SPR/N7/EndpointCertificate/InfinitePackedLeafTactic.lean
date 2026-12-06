import SPR.N7.EndpointCertificate.InfinitePackedLeafProof

/-!
# Kernel evaluation of each fixed infinite-chart leaf

If a leaf has a positively weighted strict input comparison, that
input handles strictness. Otherwise the additional exact midpoint
tests cover the relevant faces.
-/

namespace SPR.N7.EndpointCertificate

/-- Check the fixed integer data attached to one infinite-chart leaf. -/
macro "verify_infinite_leaf" : tactic =>
  `(tactic| (
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    first
    | left
      decide +kernel
    | right
      intro f hf
      rcases f with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> revert hf <;> decide +kernel))

end SPR.N7.EndpointCertificate
