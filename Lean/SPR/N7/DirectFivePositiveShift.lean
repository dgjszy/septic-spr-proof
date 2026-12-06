import SPR.N7.DirectFiveOriginBridge
import SPR.N7.DirectFiveTransport
import SPR.N7.DirectFiveSqrtInterpolation

/-!
# Excluding the doubly saturated terminal face

The two saturated spectra agree at the three reference poles. Their
square-root interpolant has three actual zeros and its fourth value
forces a lower width charge exceeding the strict head budget.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial Set

variable (F : DirectFiveGeometry)

private theorem sqrt_ratio_le_origin_ratio {v a b : ℝ} (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt ((v + a) / (v + b)) ≤ (v + a) / v := by
  have hA := add_pos_of_pos_of_nonneg hv ha
  have hB := add_pos_of_pos_of_nonneg hv hb
  have hR : 0 ≤ (v + a) / (v + b) := div_nonneg hA.le hB.le
  have hM : Real.sqrt ((v + a) / (v + b)) ≤ Real.sqrt ((v + a) / v) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left hA.le hv (le_add_of_nonneg_right hb)
  have hx : 1 ≤ (v + a) / v := (le_div_iff₀ hv).mpr (by linarith)
  apply hM.trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one.trans hx, ?_⟩
  nlinarith only [mul_nonneg (zero_le_one.trans hx) (sub_nonneg.mpr hx)]

set_option maxHeartbeats 900000 in
-- The two possible shift orders use the same four-point bound.
/-- The strict head budget excludes a terminal point with positive
shift for the actual direct width of degree at most two. -/
theorem Terminal.positive_shift_impossible {p w₀ : ℝ} (T : F.Terminal p w₀)
    (hp : 0 < p) (hwidth : F.width.natDegree ≤ 2) (hβ : 0 < T.shift)
    (hHead : 0 < F.headSlack T.w T.shift) : False := by
  let w := T.w
  let β := T.shift
  let J := F.jets
  let k := J.gain w β
  let A := J.doubleContact
  let V := F.width
  obtain ⟨x, hx, α, hα, hLow⟩ := T.positive_shift_saturated F hwidth hβ
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hg, hP⟩ :=
    F.curve_factor hp T.last_after T.shift_nonneg T.head_level T.early_neg T.late_neg T.last_neg.le
  have h₃w : c₃ < w := lt_of_le_of_ne hc₃.2 (by
    intro e
    have h := T.last_neg
    change (J.curve w β).eval w < 0 at h
    rw [hP, e, sub_self, mul_zero, mul_zero] at h
    exact lt_irrefl _ h)
  let Cref := sourceTriple c₁ c₂ c₃
  let U := sourceTriple F.u F.v w
  let L := sourceTriple x F.a F.b
  have hA (t : ℝ) : A.eval t = (t - F.a) * (t - F.b) := by
    simp only [A, J, DirectFiveJets.doubleContact, jets, directFiveBaseJets,
      eval_mul, eval_sub, eval_C, eval_X]
  have hQ (t : ℝ) : (F.upperPolynomial w β).eval t = (t + β) * (U.eval t) ^ 2 := by
    simp only [upperPolynomial, upperSquares, U, sourceTriple_eval, eval_mul, eval_pow,
      eval_add, eval_sub, eval_C, eval_X]
    ring
  have hL (t : ℝ) : (F.lowerPolynomial w β).eval t = (t + α) * (L.eval t) ^ 2 := by
    change (F.lowerPolynomial T.w T.shift).eval t = _
    rw [hLow]
    simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_sub]
    rw [show F.jets.doubleContact.eval t = _ from hA t]
    simp only [L, sourceTriple_eval]
    ring
  have hDiff (t : ℝ) :
      (t + β) * (U.eval t) ^ 2 - (t + α) * (L.eval t) ^ 2 =
        t * (k * V.eval t) * Cref.eval t := by
    have h := hL t
    rw [lowerPolynomial, eval_sub, eval_mul, eval_mul, eval_X] at h
    change (F.upperPolynomial w β).eval t - t * V.eval t * (J.curve w β).eval t =
      (t + α) * (L.eval t) ^ 2 at h
    rw [hQ, hP] at h
    simp only [Cref, sourceTriple_eval]
    change (t + β) * (U.eval t) ^ 2 - (t + α) * (L.eval t) ^ 2 =
      t * (k * V.eval t) * ((c₁ - t) * (c₂ - t) * (c₃ - t))
    linear_combination h
  have hxv := hx.2.trans (F.head_before.trans F.upper_order)
  have hvw := F.contact_gap.trans (F.lower_order.trans T.last_after)
  have hv := F.head_pos.trans (F.head_before.trans F.upper_order)
  have ha := hv.trans F.contact_gap
  have hb := ha.trans F.lower_order
  have hu := F.head_pos.trans F.head_before
  have hw := hb.trans T.last_after
  have hc₁v := hc₁.2.trans F.upper_order
  have hc₁a := hc₁v.trans F.contact_gap
  have hc₂w := hc₂.2.trans (F.lower_order.trans T.last_after)
  have hU₁ : 0 < U.eval c₁ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos (sub_pos.mpr hc₁.2) (sub_pos.mpr hc₁v))
      (sub_pos.mpr (hc₁v.trans hvw))
  have hU₂ : 0 < U.eval c₂ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (F.upper_order.trans hc₂.1))
      (sub_neg.mpr hc₂.1)) (sub_pos.mpr hc₂w)
  have hc₃v := F.contact_gap.trans (F.lower_order.trans hc₃.1)
  have hU₃ : 0 < U.eval c₃ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (F.upper_order.trans hc₃v))
      (sub_neg.mpr hc₃v)) (sub_pos.mpr h₃w)
  have hL₁ : L.eval c₁ < 0 := by
    rw [show L = sourceTriple x F.a F.b by rfl, sourceTriple_eval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (hx.2.trans hc₁.1)) (sub_pos.mpr hc₁a))
      (sub_pos.mpr (hc₁a.trans F.lower_order))
  have hL₂ : L.eval c₂ < 0 := by
    rw [show L = sourceTriple x F.a F.b by rfl, sourceTriple_eval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (hxv.trans hc₂.1)) (sub_pos.mpr hc₂.2))
      (sub_pos.mpr (hc₂.2.trans F.lower_order))
  have hL₃ : L.eval c₃ < 0 := by
    rw [show L = sourceTriple x F.a F.b by rfl, sourceTriple_eval]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (hxv.trans hc₃v))
      (sub_neg.mpr (F.lower_order.trans hc₃.1))) (sub_neg.mpr hc₃.1)
  have heq {t : ℝ} (ht : Cref.eval t = 0) :
      (t + β) * (U.eval t) ^ 2 = (t + α) * (L.eval t) ^ 2 := by
    have h := hDiff t
    rw [ht, mul_zero] at h
    exact sub_eq_zero.mp h
  have hC₁ : Cref.eval c₁ = 0 := by simp [Cref, sourceTriple_eval]
  have hC₂ : Cref.eval c₂ = 0 := by simp [Cref, sourceTriple_eval]
  have hC₃ : Cref.eval c₃ = 0 := by simp [Cref, sourceTriple_eval]
  have hc₁pos := F.head_pos.trans hc₁.1
  have hCv : Cref.eval F.v < 0 := by
    rw [show Cref = sourceTriple c₁ c₂ c₃ by rfl, sourceTriple_eval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hc₁v)
      (sub_pos.mpr hc₂.1)) (sub_pos.mpr hc₃v)
  have hUv : U.eval F.v = 0 := by simp [U, sourceTriple_eval]
  have hLv : L.eval F.v = -(F.v - x) * A.eval F.v := by
    rw [show L = sourceTriple x F.a F.b by rfl, sourceTriple_eval, hA]
    ring
  have hAv : 0 < A.eval F.v := by
    rw [hA]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr F.contact_gap)
      (sub_neg.mpr (F.contact_gap.trans F.lower_order))
  have hbd : 2 * (-Cref.eval F.v) ≤ (F.v + α) / F.v * (F.v - x) * A.eval F.v := by
    rcases le_total β α with h | h
    · let R (t : ℝ) := Real.sqrt ((t + α) / (t + β))
      have hzero {t : ℝ} (ht : 0 < t) (hU : 0 < U.eval t) (hL : L.eval t < 0)
          (hc : Cref.eval t = 0) : U.eval t + R t * L.eval t = 0 :=
        sqrt_contact_sum_zero (add_pos ht hβ) (add_pos ht hα) hU hL (heq hc)
      have h₁ := hzero hc₁pos hU₁ hL₁ hC₁
      have h₂ := hzero (hv.trans hc₂.1) hU₂ hL₂ hC₂
      have h₃ := hzero (hv.trans hc₃v) hU₃ hL₃ hC₃
      have hh := direct_sqrt_four_point_bound (x₁ := F.u) (x₂ := F.v) (x₃ := w)
        hβ.le h (add_nonneg hx.1.le hβ.le) (add_nonneg ha.le hβ.le)
        (add_nonneg hb.le hβ.le) hc₁pos hc₁v hc₂.1 (hc₂.2.trans (F.lower_order.trans hc₃.1))
        (by simpa only [U, L, R, sourceTriple_eval, mul_assoc] using And.intro h₁ (And.intro h₂ h₃))
      have hh' : 2 ≤ (U.eval F.v + R F.v * L.eval F.v) / Cref.eval F.v := by
        simpa only [U, L, Cref, R, sourceTriple_eval, mul_assoc] using hh
      have hcut := (le_div_iff_of_neg hCv).mp hh'
      rw [hUv, zero_add, hLv] at hcut
      have hcut' : 2 * (-Cref.eval F.v) ≤ R F.v * (F.v - x) * A.eval F.v := by
        linarith only [hcut]
      exact hcut'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sqrt_ratio_le_origin_ratio hv hα.le hβ.le) (sub_nonneg.mpr hxv.le)) hAv.le)
    · let R (t : ℝ) := Real.sqrt ((t + β) / (t + α))
      have hzero {t : ℝ} (ht : 0 < t) (hU : 0 < U.eval t) (hL : L.eval t < 0)
          (hc : Cref.eval t = 0) : L.eval t + R t * U.eval t = 0 := by
        have he : (t + α) * (-L.eval t) ^ 2 = (t + β) * (-U.eval t) ^ 2 := by
          simpa only [neg_sq] using (heq hc).symm
        have hh := sqrt_contact_sum_zero (add_pos ht hα) (add_pos ht hβ)
          (neg_pos.mpr hL) (neg_neg_of_pos hU) he
        change -L.eval t + R t * (-U.eval t) = 0 at hh
        linear_combination -hh
      have h₁ := hzero hc₁pos hU₁ hL₁ hC₁
      have h₂ := hzero (hv.trans hc₂.1) hU₂ hL₂ hC₂
      have h₃ := hzero (hv.trans hc₃v) hU₃ hL₃ hC₃
      have hh := direct_sqrt_four_point_bound (x₁ := x) (x₂ := F.a) (x₃ := F.b)
        hα.le h (add_nonneg hu.le hα.le) (add_nonneg hv.le hα.le)
        (add_nonneg hw.le hα.le) hc₁pos hc₁v hc₂.1 (hc₂.2.trans (F.lower_order.trans hc₃.1))
        (by simpa only [U, L, R, sourceTriple_eval, mul_assoc] using And.intro h₁ (And.intro h₂ h₃))
      have hh' : 2 ≤ (L.eval F.v + R F.v * U.eval F.v) / Cref.eval F.v := by
        simpa only [U, L, Cref, R, sourceTriple_eval, mul_assoc] using hh
      have hcut := (le_div_iff_of_neg hCv).mp hh'
      rw [hUv, mul_zero, add_zero, hLv] at hcut
      have hcut' : 2 * (-Cref.eval F.v) ≤ 1 * (F.v - x) * A.eval F.v := by
        linarith only [hcut]
      have hs : 1 ≤ (F.v + α) / F.v := (le_div_iff₀ hv).mpr (by linarith)
      exact hcut'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hs (sub_nonneg.mpr hxv.le)) hAv.le)
  have hdiff := hDiff F.v
  rw [hUv, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub, hLv] at hdiff
  have hvEq : (-Cref.eval F.v) * F.v * (k * V.eval F.v / A.eval F.v) =
      (F.v + α) * (F.v - x) ^ 2 * A.eval F.v := by
    field_simp [hAv.ne']
    linear_combination hdiff
  have hprod := mul_le_mul_of_nonneg_right hbd hv.le
  have hstage : 2 * (-Cref.eval F.v) * F.v ≤ (F.v + α) * (F.v - x) * A.eval F.v := by
    convert hprod using 1
    field_simp [hv.ne']
  have hlb : 2 * (F.v - x) ≤ k * V.eval F.v / A.eval F.v := by
    apply le_of_mul_le_mul_left ?_ (mul_pos (neg_pos.mpr hCv) hv)
    rw [hvEq]
    have h := mul_le_mul_of_nonneg_right hstage (sub_nonneg.mpr hxv.le)
    linarith only [h]
  have hfA : 0 < A.eval F.f := by
    rw [hA]
    have hf := F.head_before.trans (F.upper_order.trans F.contact_gap)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hf) (sub_neg.mpr (hf.trans F.lower_order))
  have hfv := F.head_before.trans F.upper_order
  have hfP : 0 < (J.curve w β).eval F.f := by
    rw [hP]
    exact mul_pos hg (mul_pos (mul_pos (sub_pos.mpr hc₁.1) (sub_pos.mpr (hfv.trans hc₂.1)))
      (sub_pos.mpr (hfv.trans hc₃v)))
  have hfCharge : 0 ≤ F.lowerValue w β F.f /
      ((F.f * (J.curve w β).eval F.f / k) * A.eval F.f) :=
    div_nonneg (T.lower_nonneg F.f F.head_pos.le)
      (mul_pos (div_pos (mul_pos F.head_pos hfP) hg) hfA).le
  have ht : V.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hwidth.trans_lt (by decide))
  change 0 < (1 + k * V.coeff 3) * (F.v - F.f) - k * V.eval F.v / A.eval F.v -
    F.lowerValue w β F.f / ((F.f * (J.curve w β).eval F.f / k) * A.eval F.f) at hHead
  rw [ht, mul_zero, add_zero, one_mul] at hHead
  linarith only [hHead, hfCharge, hlb, hx.2, hxv]

end SPR.N7.DirectFiveGeometry

namespace SPR.N7.DirectFiveSpectra

open Polynomial SPR.General

/-- The original five-row configuration can reach only a zero-shift
terminal point, retaining both complete strict costs. -/
theorem physical_zero_shift_terminal {K : Box 7} {P : ℝ[X]} (E : DirectFiveSpectra K P)
    (hs : K.Stable) (hf : ¬ K.HasSPR) :
    let F := E.physicalGeometry hs hf
    ∃ T : F.Terminal E.physicalHeadLevel (E.nodes 4),
      T.shift = 0 ∧ 0 < F.chordSlack (F.jets.gain T.w T.shift) ∧ 0 < F.headSlack T.w T.shift := by
  dsimp only
  let F := E.physicalGeometry hs hf
  obtain ⟨T, hc, hh⟩ := E.physical_terminal_with_costs hs hf
  have hp := (E.physicalHeadLevel_start hs hf).1
  have hβ : T.shift = 0 := by
    by_contra h
    exact T.positive_shift_impossible F hp (oddWidth_degree K)
      (lt_of_le_of_ne T.shift_nonneg (fun h₀ ↦ h h₀.symm)) hh
  exact ⟨T, hβ, hc, hh⟩

end SPR.N7.DirectFiveSpectra
