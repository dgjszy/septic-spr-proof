import Mathlib.Tactic

/-!
# The two real-root divided differences at actual reference poles

The first positive price forces the exact late-root budget.
The second positive price excludes a residual root before
all three reference poles.
-/

namespace SPR.N7

/-- The second divided difference at three distinct reference poles. -/
noncomputable def lastWordDD (p q w : ℝ) (f : ℝ → ℝ) : ℝ :=
  f p / ((p - q) * (p - w)) + f q / ((q - p) * (q - w)) +
    f w / ((w - p) * (w - q))

/-- If the residual root is early, the second exact price is
strictly negative by evaluating the same three rational values. -/
theorem lastWordDD_early_root {p q w e r : ℝ} (hr : 0 < r) (hrp : r < p)
    (hpq : p < q) (hqw : q < w) (hwe : w < e) :
    lastWordDD p q w (fun t ↦ (e - t) * |t - r| / t) < 0 := by
  have hp := hr.trans hrp
  have hq := hp.trans hpq
  have hw := hq.trans hqw
  have hpw := hpq.trans hqw
  have he := hw.trans hwe
  have h :
      lastWordDD p q w (fun t ↦ (e - t) * |t - r| / t) = -(e * r) / (p * q * w) := by
    unfold lastWordDD
    dsimp only
    rw [abs_of_pos (sub_pos.mpr hrp), abs_of_pos (sub_pos.mpr (hrp.trans hpq)),
      abs_of_pos (sub_pos.mpr (hrp.trans hpw))]
    field_simp [hp.ne', hq.ne', hw.ne', sub_ne_zero.mpr hpq.ne, sub_ne_zero.mpr hpq.ne',
      sub_ne_zero.mpr hpw.ne, sub_ne_zero.mpr hpw.ne', sub_ne_zero.mpr hqw.ne,
      sub_ne_zero.mpr hqw.ne']
    ring
  rw [h]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos he hr)) (mul_pos (mul_pos hp hq) hw)

/-- The other exact price at the same residual root forces
the late-root inequality used in the zero quadratic width face. -/
theorem lastWordDD_late_root {p q w a r : ℝ} (hp : 0 < p) (hpq : p < q)
    (hqr : q < r) (hrw : r < w)
    (hprice : 0 < lastWordDD p q w (fun t ↦ (t - a) * |t - r| / t)) :
    a * r * (w - p) * (w - q) < 2 * p * q * (w - r) * (w - a) := by
  have hq := hp.trans hpq
  have hqw := hqr.trans hrw
  have hw := hq.trans hqw
  have hpw := hpq.trans hqw
  let den := p * q * w * (w - p) * (w - q)
  have hden : 0 < den :=
    mul_pos (mul_pos (mul_pos (mul_pos hp hq) hw) (sub_pos.mpr hpw)) (sub_pos.mpr hqw)
  have h :
      lastWordDD p q w (fun t ↦ (t - a) * |t - r| / t) * den =
        2 * p * q * (w - r) * (w - a) - a * r * (w - p) * (w - q) := by
    unfold lastWordDD den
    dsimp only
    rw [abs_of_neg (sub_neg.mpr (hpq.trans hqr)), abs_of_neg (sub_neg.mpr hqr),
      abs_of_pos (sub_pos.mpr hrw)]
    field_simp [hp.ne', hq.ne', hw.ne', sub_ne_zero.mpr hpq.ne, sub_ne_zero.mpr hpq.ne',
      sub_ne_zero.mpr hpw.ne, sub_ne_zero.mpr hpw.ne', sub_ne_zero.mpr hqw.ne,
      sub_ne_zero.mpr hqw.ne']
    ring
  have hz := mul_pos hprice hden
  rw [h] at hz
  exact sub_pos.mp hz

/-- The real residual root of the actual lower spectrum lies
in one of the two sign intervals of the reference cubic. -/
theorem lastWord_realRoot_interval {p q w r W P : ℝ}
    (hpq : p < q) (hqw : q < w) (hW : 0 < W) (hrp : r ≠ p) (hrq : r ≠ q)
    (hrw : r ≠ w) (hS : P ^ 2 = (p - r) * (q - r) * (w - r) * W) :
    r < p ∨ q < r ∧ r < w := by
  have hb : 0 < (p - r) * (q - r) * (w - r) := by
    have hn : 0 ≤ (p - r) * (q - r) * (w - r) * W := by rw [← hS]; positivity
    exact (le_iff_lt_or_eq.mp (nonneg_of_mul_nonneg_left hn hW)).resolve_right
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hrp.symm) (sub_ne_zero.mpr hrq.symm))
        (sub_ne_zero.mpr hrw.symm)).symm
  rcases lt_or_gt_of_ne hrp with hl | hl
  · exact Or.inl hl
  · rcases lt_or_gt_of_ne hrq with hh | hh
    · have hneg := mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr hh)) (sub_pos.mpr (hh.trans hqw))
      exact (hneg.not_gt hb).elim
    · refine Or.inr ⟨hh, ?_⟩
      exact sub_pos.mp (pos_of_mul_pos_right hb
        (mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hh)).le)

end SPR.N7
