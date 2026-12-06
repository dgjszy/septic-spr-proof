import SPR.N7.DirectFiveConfiguration
import SPR.N7.DirectFiveSpectralFlow

/-!
# Initial values from the actual five rows

The fixed-head chart starts at the actual five contacts and uses the
original ordinary width. Its starting level is positive, and the
lower spectral value is the actual weak lower corner spectrum.
-/

namespace SPR.N7.DirectFiveSpectra

open Polynomial SPR.General SPR.General.RadiusBound

variable {K : Box 7} {P : ℝ[X]} (E : DirectFiveSpectra K P)

/-- The fixed data of the transport formed from the original rows. -/
noncomputable def physicalGeometry (hs : K.Stable) (hf : ¬ K.HasSPR) : DirectFiveGeometry where
  f := E.upperEvenRoots 0
  u := E.nodes 0
  v := E.nodes 1
  a := E.nodes 2
  b := E.nodes 3
  width := oddWidth K
  head_pos := E.first_even_pos
  head_before := E.first_even_before_first_pole.trans E.first_pole_before
  upper_order := E.nodes_order (by decide)
  contact_gap := E.nodes_order (by decide)
  lower_order := E.nodes_order (by decide)
  width_degree := (oddWidth_degree K).trans (by decide)
  width_coeff_nonneg := oddWidth_coeff_nonneg K
  width_pos t ht := (parity_widths_pos hs hf ht).2

/-- The level of the fixed head test at the original configuration. -/
noncomputable def physicalHeadLevel : ℝ :=
  (oddAxis P).eval (E.upperEvenRoots 0) /
    DirectFiveJets.outer (E.nodes 4) E.β (E.upperEvenRoots 0)

/-- The original reference lies on the positive regular branch, with
the same head coordinate and the actual negative-root shift. -/
theorem physicalHeadLevel_start (hs : K.Stable) (hf : ¬ K.HasSPR) :
    let F := E.physicalGeometry hs hf
    let p := E.physicalHeadLevel
    let w := E.nodes 4
    0 < p ∧ F.jets.headShift F.f p w = E.β ∧ F.jets.RegularHead F.f p w := by
  dsimp only
  let F := E.physicalGeometry hs hf
  let p := E.physicalHeadLevel
  let w := E.nodes 4
  let J := F.jets
  change 0 < p ∧ J.headShift F.f p w = E.β ∧ J.RegularHead F.f p w
  have h₁ := E.first_even_before_first_pole
  obtain ⟨h₂, h₃⟩ := E.poles_ordered
  have hfw : F.f < w := h₁.trans (E.first_pole_before.trans (E.nodes_order (by decide)))
  have hd : 0 < DirectFiveJets.outer w E.β F.f :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hfw)) (add_pos F.head_pos E.beta_pos)
  have he : J.curve w E.β = oddAxis P := (E.reference_eq_baseJets hs hf).symm
  have hc : 0 < (oddAxis P).eval F.f := by
    rw [E.reference_odd]
    exact mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂)))
      (sub_pos.mpr (h₁.trans (h₂.trans h₃)))
  have hp : 0 < p := div_pos hc hd
  have hle : (J.curve w E.β).eval F.f = p * DirectFiveJets.outer w E.β F.f := by
    rw [he]
    exact (div_mul_cancel₀ _ hd.ne').symm
  have ha : 0 < F.a := F.head_pos.trans (F.head_before.trans (F.upper_order.trans F.contact_gap))
  have hb := ha.trans F.lower_order
  have hna : -E.β ≠ J.a := (neg_lt_zero.mpr E.beta_pos |>.trans ha).ne
  have hnb : -E.β ≠ J.b := (neg_lt_zero.mpr E.beta_pos |>.trans hb).ne
  have hshift : 0 < J.shiftGain w := by
    rw [J.shiftGain_eq F.lower_order.ne hna hnb, he, E.reference_odd]
    have hneg := (neg_lt_zero.mpr E.beta_pos).trans E.first_pole_pos
    have hne : J.doubleContact.eval (-E.β) ≠ 0 := by
      simp only [DirectFiveJets.doubleContact, eval_mul, eval_sub, eval_C, eval_X]
      exact mul_ne_zero (sub_ne_zero.mpr hna) (sub_ne_zero.mpr hnb)
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hneg) (sub_pos.mpr (hneg.trans h₂)))
      (sub_pos.mpr (hneg.trans (h₂.trans h₃)))) (sq_pos_of_ne_zero hne)
  have hC := J.head_coefficient_neg F.lower_order.ne hle
    (add_pos F.head_pos E.beta_pos) F.head_doubleContact_ne hshift
  have hRoot := (E.nodes_order (by decide : (3 : Fin 5) < 4))
  have hwa : w ≠ J.a := (F.lower_order.trans hRoot).ne'
  have hwb : w ≠ J.b := hRoot.ne'
  have hlast : 0 < J.lastGain w E.β := by
    rw [J.lastGain_eq F.lower_order.ne hwa hwb, he, E.reference_odd]
    have h₃w := E.early_third_gap
    have hne : J.doubleContact.eval w ≠ 0 := by
      simp only [DirectFiveJets.doubleContact, eval_mul, eval_sub, eval_C, eval_X]
      exact mul_ne_zero (sub_ne_zero.mpr hwa) (sub_ne_zero.mpr hwb)
    apply div_pos _ (sq_pos_of_ne_zero hne)
    apply neg_pos.mpr
    exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (h₂.trans (h₃.trans h₃w)))
        (sub_neg.mpr (h₃.trans h₃w))) (sub_neg.mpr h₃w))
  have hβ := (J.eq_headShift hC.ne hle).symm
  refine ⟨hp, hβ, hfw, ?_, hC.ne, hshift, ?_⟩
  · rw [hβ]
    exact E.beta_pos
  · rwa [hβ]

/-- The lower spectrum at the starting parameters is exactly the actual
lower corner of the original stable box. -/
theorem physical_lowerValue_start (hs : K.Stable) (hf : ¬ K.HasSPR) {t : ℝ} (ht : 0 ≤ t) :
    (E.physicalGeometry hs hf).lowerValue (E.nodes 4) E.β t =
      (pairingSpectrum 7 (parityCorner K true false) P).eval t := by
  unfold DirectFiveGeometry.lowerValue
  rw [show ((E.physicalGeometry hs hf).jets.curve (E.nodes 4) E.β) = oddAxis P
    from (E.reference_eq_baseJets hs hf).symm]
  have h := E.spectrum_difference t ht
  rw [E.upper_factor] at h
  simp only [physicalGeometry, DirectFiveGeometry.earlyProduct, DirectFiveJets.outer]
  linear_combination h

end SPR.N7.DirectFiveSpectra
