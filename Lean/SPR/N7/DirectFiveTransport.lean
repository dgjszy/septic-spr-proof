import SPR.N7.DirectFiveInitial
import SPR.N7.DirectFiveTransportPrices

/-!
# Transport from the original five actual contacts

If the lower spectrum already vanishes below the head, the original
configuration is a terminal point. Otherwise the physical regular
branch continues to a terminal point with the same head level.
-/

namespace SPR.N7.DirectFiveSpectra

open Polynomial Set SPR.General SPR.General.RadiusBound

variable {K : Box 7} {P : ℝ[X]} (E : DirectFiveSpectra K P)

/-- The actual five-contact configuration gives a terminal configuration
in its own physical chart. -/
theorem physical_exists_terminal (hs : K.Stable) (hf : ¬ K.HasSPR) :
    Nonempty ((E.physicalGeometry hs hf).Terminal E.physicalHeadLevel (E.nodes 4)) := by
  let F := E.physicalGeometry hs hf
  let p := E.physicalHeadLevel
  let w := E.nodes 4
  let J := F.jets
  let β := J.headShift F.f p w
  obtain ⟨hp, hβ, hHead⟩ := E.physicalHeadLevel_start hs hf
  have hβ' : β = E.β := hβ
  have hCurve : J.curve w β = oddAxis P := by
    rw [hβ']
    exact (E.reference_eq_baseJets hs hf).symm
  have hlevel := J.curve_headShift_level hHead.coefficient_ne
  have hb : F.b < w := E.nodes_order (by decide)
  obtain ⟨h₁, h₂⟩ := E.poles_ordered
  have hu : (J.curve w β).eval F.u < 0 := by
    rw [hCurve, E.reference_odd]
    have hu₂ := F.upper_order.trans E.late_first_gap
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr E.first_pole_before) (sub_pos.mpr hu₂))
      (sub_pos.mpr (hu₂.trans h₂))
  have hv : (J.curve w β).eval F.v < 0 := by
    rw [hCurve, E.reference_odd]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (E.first_pole_before.trans F.upper_order))
      (sub_pos.mpr E.late_first_gap)) (sub_pos.mpr (E.late_first_gap.trans h₂))
  have hw : (J.curve w β).eval w < 0 := by
    rw [hCurve, E.reference_odd]
    have h₃ := E.early_third_gap
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (h₁.trans (h₂.trans h₃))) (sub_neg.mpr (h₂.trans h₃)))
      (sub_neg.mpr h₃)
  have hlower (t : ℝ) (ht : 0 ≤ t) :
      F.lowerValue w β t = ((t - F.a) * (t - F.b)) ^ 2 * E.residual.eval t := by
    rw [hβ']
    change (E.physicalGeometry hs hf).lowerValue (E.nodes 4) E.β t = _
    rw [E.physical_lowerValue_start hs hf ht, E.lower_factor]
    simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]
    rfl
  have hweak (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F.lowerValue w β t := by
    rw [hlower t ht]
    exact mul_nonneg (sq_nonneg _) (E.residual_weak t ht)
  by_cases hzero : ∃ t ∈ Ioo (0 : ℝ) F.f, F.lowerValue w β t = 0
  · obtain ⟨_, _, _, _, _, _, hg, _⟩ :=
      F.curve_factor hp hb hHead.shift_pos.le hlevel hu hv hw.le
    exact ⟨⟨w, β, hb, le_rfl, hHead.shift_pos.le, hlevel, hu, hv, hw, hg, le_rfl, hweak,
      Or.inr hzero⟩⟩
  · apply F.exists_terminal hp _ hweak
    refine ⟨hb, hHead.coefficient_ne, hHead.shift_pos, hu, hv, hw, ?_⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with ht₀ | ht₀
    · rw [← ht₀, hlower _ le_rfl]
      have ha := F.head_pos.trans (F.head_before.trans (F.upper_order.trans F.contact_gap))
      have hb' := ha.trans F.lower_order
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha.ne)
        (sub_ne_zero.mpr hb'.ne))) E.residual_pos_zero
    rcases eq_or_lt_of_le ht.2 with htf | htf
    · rw [htf, hlower _ F.head_pos.le]
      have hfa := F.head_before.trans (F.upper_order.trans F.contact_gap)
      have hfb := hfa.trans F.lower_order
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hfa.ne)
        (sub_ne_zero.mpr hfb.ne))) (E.headResidual_pos hs)
    · exact lt_of_le_of_ne (hweak t ht₀.le) (by
        intro h
        exact hzero ⟨t, ⟨ht₀, htf⟩, h.symm⟩)

/-- The actual starting gain is one, and its two full slacks are exactly
the original strict C06 slacks. -/
theorem physical_start_costs (hs : K.Stable) (hf : ¬ K.HasSPR) :
    let F := E.physicalGeometry hs hf
    let w := E.nodes 4
    F.jets.gain w E.β = 1 ∧ 0 < F.chordSlack 1 ∧ 0 < F.headSlack w E.β := by
  dsimp only
  let F := E.physicalGeometry hs hf
  let w := E.nodes 4
  have hP : F.jets.curve w E.β = oddAxis P := (E.reference_eq_baseJets hs hf).symm
  have htr : oddAxis P = sourceTriple (E.poles 0) (E.poles 1) (E.poles 2) := by
    apply Polynomial.funext
    intro t
    rw [E.reference_odd, sourceTriple_eval]
  have hd : (sourceTriple (E.poles 0) (E.poles 1) (E.poles 2)).natDegree = 3 := by
    rw [sourceTriple_factors, sourceTriple_lc, natDegree_C_mul (by norm_num), nodeProduct_degree]
    decide
  have hcoeff : (sourceTriple (E.poles 0) (E.poles 1) (E.poles 2)).coeff 3 = -1 := by
    calc
      _ = (sourceTriple (E.poles 0) (E.poles 1) (E.poles 2)).coeff
          (sourceTriple (E.poles 0) (E.poles 1) (E.poles 2)).natDegree :=
        congrArg (sourceTriple (E.poles 0) (E.poles 1) (E.poles 2)).coeff hd.symm
      _ = -1 := coeff_natDegree.trans (sourceTriple_lc _ _ _)
  have hg : F.jets.gain w E.β = 1 := by
    unfold DirectFiveJets.gain
    rw [hP, htr, hcoeff]
    norm_num
  obtain ⟨hc, hh⟩ := E.strict_costs
  refine ⟨hg, ?_, ?_⟩
  · simpa only [DirectFiveGeometry.chordSlack, DirectFiveGeometry.earlyProduct,
      physicalGeometry, one_mul] using hc
  have htop : F.width.coeff 3 = 0 :=
    coeff_eq_zero_of_natDegree_lt ((oddWidth_degree K).trans_lt (by decide))
  have hA (t : ℝ) : F.jets.doubleContact.eval t = (t - F.a) * (t - F.b) := by
    simp only [DirectFiveJets.doubleContact, DirectFiveGeometry.jets, directFiveBaseJets,
      eval_mul, eval_sub, eval_X, eval_C]
  have hAf := F.head_doubleContact_ne
  rw [hA] at hAf
  have hT : E.polePolynomial.eval F.f = F.f * (oddAxis P).eval F.f := by
    rw [E.polePolynomial_eval, E.reference_odd]
    ring
  have hLow : F.lowerValue w E.β F.f = ((F.f - F.a) * (F.f - F.b)) ^ 2 *
      E.residual.eval F.f := by
    rw [E.physical_lowerValue_start hs hf F.head_pos.le, E.lower_factor]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rfl
  have hh' : F.width.eval F.v / ((F.v - F.a) * (F.v - F.b)) +
      ((F.f - F.a) * (F.f - F.b)) * E.residual.eval F.f / E.polePolynomial.eval F.f <
      F.v - F.f := hh
  unfold DirectFiveGeometry.headSlack
  dsimp only
  rw [hg, htop, mul_zero, add_zero, one_mul, hP, div_one, ← hT, hLow, hA, hA]
  rw [show ((F.f - F.a) * (F.f - F.b)) ^ 2 * E.residual.eval F.f /
      (E.polePolynomial.eval F.f * ((F.f - F.a) * (F.f - F.b))) =
      ((F.f - F.a) * (F.f - F.b)) * E.residual.eval F.f / E.polePolynomial.eval F.f by
    rw [mul_comm (E.polePolynomial.eval F.f), div_mul_eq_div_div, pow_two,
      mul_assoc, mul_div_cancel_left₀ _ hAf]]
  rw [one_mul, sub_sub]
  exact sub_pos.mpr hh'

/-- The original five rows yield a terminal configuration with both
complete strict costs. -/
theorem physical_terminal_with_costs (hs : K.Stable) (hf : ¬ K.HasSPR) :
    let F := E.physicalGeometry hs hf
    ∃ T : F.Terminal E.physicalHeadLevel (E.nodes 4),
      0 < F.chordSlack (F.jets.gain T.w T.shift) ∧ 0 < F.headSlack T.w T.shift := by
  dsimp only
  let F := E.physicalGeometry hs hf
  let p := E.physicalHeadLevel
  let w := E.nodes 4
  obtain ⟨T⟩ := E.physical_exists_terminal hs hf
  obtain ⟨hp, hb, hR⟩ := E.physicalHeadLevel_start hs hf
  obtain ⟨hg, hc, hh⟩ := E.physical_start_costs hs hf
  have hc' : 0 < F.chordSlack (F.jets.gain w E.β) := by
    rw [hg]
    exact hc
  have hl := F.jets.curve_headShift_level hR.coefficient_ne
  have hl' : (F.jets.curve w E.β).eval F.f = p * DirectFiveJets.outer w E.β F.f := by
    change (F.jets.curve w (F.jets.headShift F.f p w)).eval F.f =
      p * DirectFiveJets.outer w (F.jets.headShift F.f p w) F.f at hl
    rwa [hb] at hl
  exact ⟨T, (T.strict_costs F hp hb.symm E.beta_pos.le hl' hc' hh).2.2⟩

end SPR.N7.DirectFiveSpectra
