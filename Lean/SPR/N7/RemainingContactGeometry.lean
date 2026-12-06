import SPR.N7.RemainingContactMoments

/-!
# Original vertices and phase rows of the surviving certificates

Every finite contact of the canonical certificate still minimizes the actual
ordinary coefficient pairing. One height determines both end-axis values
and the pairing with every ordinary numerator.
-/

namespace SPR.N7

open Polynomial Complex SPR.General SPR.General.RadiusBound

noncomputable section

/-- Recover the two physical axis evaluations from the signed height
on the imaginary axis. -/
theorem physical_height_axes {a b : ℝ[X]} {w l : ℝ} (hw : w ≠ 0)
    (h : Segment.value a (axis w) = axis w * (l : ℂ) * Segment.value b (axis w)) :
    (evenAxis a).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l ∧
    (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [axis, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    zero_mul, mul_zero, one_mul, zero_sub, zero_add, sub_zero,
    value_evenAxis, value_oddAxis] at hr hi
  refine ⟨?_, (mul_left_cancel₀ hw) ?_⟩
  · linear_combination hr
  · linear_combination hi

/-- The sign of each weak axis selects the lower or upper axis of the
actual minimizing ordinary vertex. -/
theorem contactVertex_eq_parityCorner (K : Box 7) (b : ℝ[X]) {w : ℝ} (hw : 0 < w)
    (he : (evenAxis b).eval (w ^ 2) ≠ 0) (ho : (oddAxis b).eval (w ^ 2) ≠ 0) :
    contactVertex K b w = parityCorner K (decide ((evenAxis b).eval (w ^ 2) < 0))
      (decide ((oddAxis b).eval (w ^ 2) < 0)) := by
  let x := w ^ 2
  let F := (evenAxis b).eval x
  let G := (oddAxis b).eval x
  have hx : 0 < x := sq_pos_of_pos hw
  have hpos2 : 0 < (-x) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hx.ne')
  have hneg3 : (-x) ^ 3 < 0 := by
    rw [pow_succ]
    exact mul_neg_of_pos_of_neg hpos2 (neg_neg_of_pos hx)
  have hneg : -x < 0 := neg_neg_of_pos hx
  have hF : F < 0 ∨ 0 < F := lt_or_gt_of_ne he
  have hG : G < 0 ∨ 0 < G := lt_or_gt_of_ne ho
  unfold contactVertex parityCorner
  congr 1
  funext j
  rcases hF with hF | hF <;> rcases hG with hG | hG
  all_goals
    fin_cases j
    all_goals
      norm_num [contactSlope, ← show x = w ^ 2 from rfl, ← show F = (evenAxis b).eval x from rfl,
        ← show G = (oddAxis b).eval x from rfl,
        hF, hG, hF.not_gt, hG.not_gt,
        mul_pos_iff, mul_neg_iff, hx, hx.not_gt, hneg, hneg.not_gt, hpos2, hpos2.not_gt,
        hneg3, hneg3.not_gt]

/-- The finite witness uses actual parity corners and recovers both axis
values from the same signed height and the same weak reference. -/
theorem FiniteContactWitness.corner_axes {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    let b := numeratorPoly D.weak
    let x := (T.frequency i) ^ 2
    let F := (evenAxis b).eval x
    let G := (oddAxis b).eval x
    F ≠ 0 ∧ G ≠ 0 ∧
    T.denominator i = parityCorner K (decide (F < 0)) (decide (G < 0)) ∧
    (evenAxis (T.denominator i)).eval x = -x * G * T.height i ∧
    (oddAxis (T.denominator i)).eval x = F * T.height i := by
  obtain ⟨hw, _, _, hval⟩ := T.physical i hi
  obtain ⟨he, ho⟩ := physical_height_axes hw.ne' hval
  have hc := pairing_of_contact_height (f := numeratorPoly D.weak) he ho
  simp only [mul_comm (oddAxis (numeratorPoly D.weak)), sub_self, eval_zero, mul_zero] at hc
  obtain ⟨hb, hd, _, hw', _⟩ := weakReference_properties hs D
  obtain ⟨⟨j, hj, hjw⟩, ⟨k, hk, hkw⟩⟩ := active_parity_widths_of_failure hs hf
  have hdb : 2 ≤ (numeratorPoly D.weak).natDegree := by omega
  obtain ⟨hF, hG⟩ := weak_contact_axis_values_ne_zero hs (T.member i) hb hdb
    (natDegree_numeratorPoly_le _) hw' ⟨j, hj, sub_pos.mp hjw⟩ ⟨k, hk, sub_pos.mp hkw⟩
    hw.ne' hc
  have hver := eq_contactVertex_of_active_axes hs (T.member i) hw' hw.ne' hc hF hG
  exact ⟨hF, hG, hver.trans (contactVertex_eq_parityCorner K _ hw hF hG), he, ho⟩

end

end SPR.N7
