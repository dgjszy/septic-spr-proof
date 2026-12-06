import SPR.N7.DirectFiveTerminal

/-!
# Both complete strict costs survive transport

On the fixed physical head level, the full lower-spectrum charge and the
chord cost are affine functions of the width gain. Their zero-gain
values are strictly positive, so every smaller nonnegative gain
preserves the two original strict inequalities.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial

variable (F : DirectFiveGeometry)

/-- The chord slack with the width gain included. -/
noncomputable def chordSlack (k : ℝ) : ℝ :=
  1 + k * ((F.width.eval F.b / F.earlyProduct F.b -
    F.width.eval F.a / F.earlyProduct F.a) / (F.b - F.a))

/-- The complete head slack in the transported chart. The lower
spectrum is divided by one fixed double-contact factor and by the
scaled reference odd value times the head coordinate. -/
noncomputable def headSlack (w β : ℝ) : ℝ :=
  let k := F.jets.gain w β
  (1 + k * F.width.coeff 3) * (F.v - F.f) -
    k * F.width.eval F.v / F.jets.doubleContact.eval F.v -
    F.lowerValue w β F.f /
      ((F.f * (F.jets.curve w β).eval F.f / k) * F.jets.doubleContact.eval F.f)

private noncomputable def headSlope (p : ℝ) : ℝ :=
  F.width.coeff 3 * (F.v - F.f) -
    F.width.eval F.v / F.jets.doubleContact.eval F.v +
    F.width.eval F.f / F.jets.doubleContact.eval F.f -
    F.earlyProduct F.f ^ 2 / (F.f * F.jets.doubleContact.eval F.f * p)

/-- The fixed level preserves the entire affine expression for the head
slack, including the contribution of the lower spectrum. -/
theorem headSlack_eq_affine {p w β : ℝ} (hp : 0 < p) (hfw : F.f < w) (hβ : 0 ≤ β)
    (hlevel : (F.jets.curve w β).eval F.f = p * DirectFiveJets.outer w β F.f) :
    F.headSlack w β = (F.v - F.f) + F.jets.gain w β * F.headSlope p := by
  have ha : F.jets.doubleContact.eval F.v ≠ 0 := by
    simpa only [DirectFiveJets.doubleContact, jets, directFiveBaseJets, eval_mul, eval_sub,
      eval_C, eval_X] using mul_ne_zero (sub_ne_zero.mpr F.contact_gap.ne)
      (sub_ne_zero.mpr (F.contact_gap.trans F.lower_order).ne)
  have houter : 0 < DirectFiveJets.outer w β F.f :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hfw)) (add_pos_of_pos_of_nonneg F.head_pos hβ)
  unfold headSlack headSlope lowerValue
  dsimp only
  rw [hlevel, mul_right_comm F.f (F.width.eval F.f)
    (p * DirectFiveJets.outer w β F.f)]
  exact direct_five_fixed_head_slack hp.ne' F.head_pos.ne' houter.ne'
    F.head_doubleContact_ne ha

/-- At a terminal parameter, the two slacks have the same strictly
positive lower bounds supplied by the original and zero-gain slacks. -/
theorem Terminal.strict_costs {p w₀ β₀ : ℝ} (T : F.Terminal p w₀) (hp : 0 < p)
    (hβ₀ : β₀ = F.jets.headShift F.f p w₀) (hβ : 0 ≤ β₀)
    (hlevel₀ : (F.jets.curve w₀ β₀).eval F.f = p * DirectFiveJets.outer w₀ β₀ F.f)
    (hc : 0 < F.chordSlack (F.jets.gain w₀ β₀)) (hh : 0 < F.headSlack w₀ β₀) :
    min 1 (F.chordSlack (F.jets.gain w₀ β₀)) ≤ F.chordSlack (F.jets.gain T.w T.shift) ∧
      min (F.v - F.f) (F.headSlack w₀ β₀) ≤ F.headSlack T.w T.shift ∧
      0 < F.chordSlack (F.jets.gain T.w T.shift) ∧ 0 < F.headSlack T.w T.shift := by
  have hfw := F.head_before.trans (F.upper_order.trans (F.contact_gap.trans
    (F.lower_order.trans T.last_after)))
  have hkle : F.jets.gain T.w T.shift ≤ F.jets.gain w₀ β₀ := by
    rw [hβ₀]
    exact T.gain_le_start
  have hC : min 1 (F.chordSlack (F.jets.gain w₀ β₀)) ≤
      F.chordSlack (F.jets.gain T.w T.shift) :=
    direct_five_affine_slack_bound T.gain_pos.le hkle
  have hH : min (F.v - F.f) (F.headSlack w₀ β₀) ≤ F.headSlack T.w T.shift := by
    rw [F.headSlack_eq_affine hp (hfw.trans_le T.last_le_start) hβ hlevel₀,
      F.headSlack_eq_affine hp hfw T.shift_nonneg T.head_level]
    exact direct_five_affine_slack_bound T.gain_pos.le hkle
  exact ⟨hC, hH, (lt_min zero_lt_one hc).trans_le hC,
    (lt_min (sub_pos.mpr (F.head_before.trans F.upper_order)) hh).trans_le hH⟩

end SPR.N7.DirectFiveGeometry
