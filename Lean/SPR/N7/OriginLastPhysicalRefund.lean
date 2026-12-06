import SPR.N7.OriginLastRefund
import SPR.N7.LastWordLateTransport

/-!
# The original physical early gap and its exact normalized reading

One reciprocal chart gives the two fractional spacings and the
late-gap bound. The early refund inequality returns on precisely
the same physical poles and upper contact.
-/

namespace SPR.N7

/-- Two physical gap ratios read from the same positive reciprocal chart. -/
theorem originLast_physical_spacings {m T a y d e : ℝ}
    (hm : 0 < m) (hay : a < y) (hyd : y < d) (hde : d < e) (heT : e < T) :
    let q := lastWordLatePhysical m T
    (q y - q a) / (q d - q y) = (y - a) * (T - d) / ((d - y) * ((T - y) + (y - a))) ∧
      q y / (q e - q y) = ((T - y) - (e - y)) / (e - y) := by
  let q := lastWordLatePhysical m T
  have hyT := hyd.trans (hde.trans heT)
  have haT := hay.trans hyT
  have hdT := hde.trans heT
  have h₁ := lastWordLatePhysical_sub (m := m) haT hyT
  have h₂ := lastWordLatePhysical_sub (m := m) hyT hdT
  have h₃ := lastWordLatePhysical_sub (m := m) hyT heT
  change (q y - q a) / (q d - q y) = _ ∧ q y / (q e - q y) = _
  rw [h₁, h₂, h₃]
  unfold q lastWordLatePhysical
  rw [show T - y + (y - a) = T - a by ring]
  constructor
  · field_simp [hm.ne', (sub_pos.mpr haT).ne', (sub_pos.mpr hdT).ne',
      (sub_pos.mpr hyT).ne', (sub_pos.mpr hyd).ne'] <;> ring
  · field_simp [hm.ne', (sub_pos.mpr hyT).ne', (sub_pos.mpr heT).ne',
      (sub_pos.mpr (hyd.trans hde)).ne'] <;> ring

/-- The actual two-contact ratios are the barycentric coordinates of
the same physical window, giving the exact early-charge factor. -/
theorem originLast_physical_refund_factor {a y c d : ℝ}
    (hay : a < y) (hyc : y < c) (hcd : c < d) :
    let g := (y - a) / (d - y)
    let τ := (c - y) / (d - y)
    0 < g ∧ 0 < τ ∧ τ < 1 ∧
      ((d - y) / (d - c)) * ((y - a) / (c - a)) = g / ((1 - τ) * (g + τ)) := by
  let g := (y - a) / (d - y)
  let τ := (c - y) / (d - y)
  have hyd := hyc.trans hcd
  have hdy := sub_pos.mpr hyd
  have hg : 0 < g := div_pos (sub_pos.mpr hay) hdy
  have hτ : 0 < τ := div_pos (sub_pos.mpr hyc) hdy
  have hτ₁ : τ < 1 := (div_lt_one hdy).mpr (sub_lt_sub_right hcd _)
  have hnum : 1 - τ = (d - c) / (d - y) := by
    unfold τ
    field_simp [hdy.ne']
    ring
  have hden : g + τ = (c - a) / (d - y) := by
    unfold g τ
    rw [← add_div]
    ring
  refine ⟨hg, hτ, hτ₁, ?_⟩
  rw [hnum, hden]
  field_simp [hdy.ne', (sub_pos.mpr hcd).ne', (sub_pos.mpr (hay.trans hyc)).ne']

end SPR.N7
