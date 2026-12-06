import SPR.N7.NormalizedInteriorContacts
import SPR.N7.CornerComparisons

/-!
# The actual corner spectra of an all-interior box

The original even and odd ends give the pairings at positive squared
frequencies. At an even reference zero the two lower spectra agree,
and changing only the odd end adds exactly the original odd width.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The even and odd axes of a real corner give the normalized cleared spectrum. -/
theorem interior_corner_spectrum_eval {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (e o : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (pairingSpectrum 7 (parityCorner K e o) B.core).eval x =
      (evenAxis B.core).eval x * (evenEnd K e).eval x +
      x * (oddAxis B.core).eval x * (oddEnd K o).eval x := by
  have h := pairingSpectrum_eval_frequency (parityCorner_mem K e o).2.1.le
    (interior_reference_pairing hs hf D B hk).1.le (Real.sqrt x)
  rwa [pairing_axes, Real.sq_sqrt hx, evenAxis_parityCorner, oddAxis_parityCorner] at h

/-- At an even reference root the cleared spectrum uses the odd corner end alone. -/
theorem interior_corner_spectrum_at_even_root {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (e o : Bool) {x : ℝ} (hx : 0 ≤ x) (he : (evenAxis B.core).eval x = 0) :
    (pairingSpectrum 7 (parityCorner K e o) B.core).eval x =
      x * (oddAxis B.core).eval x * (oddEnd K o).eval x := by
  rw [interior_corner_spectrum_eval hs hf D B hk e o hx, he, zero_mul, zero_add]

/-- Moving from the lower to the upper odd end adds the ordinary odd
width multiplied by the squared frequency and the odd reference axis. -/
theorem interior_corner_add_odd_width {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (e : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (pairingSpectrum 7 (parityCorner K e true) B.core).eval x =
      (pairingSpectrum 7 (parityCorner K e false) B.core).eval x +
        x * (oddAxis B.core).eval x * (oddWidth K).eval x := by
  rw [interior_corner_spectrum_eval hs hf D B hk e true hx,
    interior_corner_spectrum_eval hs hf D B hk e false hx, ← eval_oddEnd_sub_oddEnd]
  ring

end SPR.N7
