import SPR.N7.DirectFiveTransportInput
import SPR.N7.DirectFiveBase

/-!
# The actual reference on the interpolation family

The original five contacts recover the starting value of the physical
Hermite family with the same ordinary odd width.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

namespace DirectFiveSpectra

variable {K : Box 7} {P : ℝ[X]} (E : DirectFiveSpectra K P)

/-- The starting value of the physical interpolation family is precisely
the odd axis of the original weak reference. -/
theorem reference_eq_baseJets (hs : K.Stable) (hf : ¬ K.HasSPR) :
    oddAxis P =
      (directFiveBaseJets (oddWidth K) (E.nodes 0) (E.nodes 1) (E.nodes 2) (E.nodes 3)).curve
        (E.nodes 4) E.β := by
  have ha : 0 < E.nodes 2 := E.first_pole_pos.trans <|
    E.first_pole_before.trans (E.nodes_order (by decide))
  have hb : 0 < E.nodes 3 := ha.trans (E.nodes_order (by decide))
  have hVa := (parity_widths_pos hs hf ha).2
  have hVb := (parity_widths_pos hs hf hb).2
  rw [directFiveBaseJets_curve_eq (mul_pos ha hVa).ne' (mul_pos hb hVb).ne']
  have he :
      (fun t : ℝ ↦ E.upperSpectrum.eval t / (t * (oddWidth K).eval t)) =
      (fun t ↦ (E.nodes 4 - t) ^ 2 * ((t + E.β) * fiveBase (oddWidth K)
        (E.nodes 0) (E.nodes 1) t)) := by
    funext t
    change ((pairingSpectrum 7 (parityCorner K true true) P).eval t) / _ = _
    rw [E.upper_factor]
    simp only [fiveBase, mul_div_assoc]
    ring
  have h := E.reference_eq_directHermite hs hf
  dsimp only at h
  rw [he] at h
  have ha' := congrFun he (E.nodes 2)
  have hb' := congrFun he (E.nodes 3)
  rw [ha', hb'] at h
  exact h

end DirectFiveSpectra

end SPR.N7
