import SPR.N7.DirectFiveReducedChart

/-!
# The nonpositive-root face of the reduced residual

The same four-point bound applies when one root of the weighted cubic
is the negative of the smaller outer constant. The shifted root is
then zero. The strict origin head price excludes the whole face.
-/

namespace SPR.N7.DirectFiveGeometry.ReducedChart

open Polynomial Set

/-- The zero-shift chart cannot have a quadratic residual with two
nonpositive real roots, including a root at the origin. -/
theorem nonpositive_roots_impossible {F : DirectFiveGeometry} {w : ℝ}
    (E : F.ReducedChart w) {d e : ℝ} (he : 0 ≤ e) (hed : e ≤ d)
    (hshape : E.H = (X + C d) * (X + C e)) : False := by
  let U := E.upper
  let V := E.width
  let D := E.reference
  let A := F.jets.doubleContact
  let L := sourceTriple (-e) F.a F.b
  let R (t : ℝ) := Real.sqrt ((t + d) / (t + e))
  have hd := he.trans hed
  have hv := F.head_pos.trans (F.head_before.trans F.upper_order)
  have ha := hv.trans F.contact_gap
  have hb := ha.trans F.lower_order
  have hc₁ := F.head_pos.trans E.first_gap.1
  have h₁v := E.first_gap.2.trans F.upper_order
  have h₁a := h₁v.trans F.contact_gap
  have h₂v := E.second_gap.1
  have h₂a := E.second_gap.2
  have h₃b := E.last_gap.1
  have h₃w := E.last_gap.2
  have h₃v := F.contact_gap.trans (F.lower_order.trans h₃b)
  have h₂w := h₂a.trans (F.lower_order.trans (h₃b.trans h₃w))
  have hA (t : ℝ) : A.eval t = (t - F.a) * (t - F.b) := by
    simp only [A, DirectFiveJets.doubleContact, jets, directFiveBaseJets,
      eval_mul, eval_sub, eval_X, eval_C]
  have hL (t : ℝ) : L.eval t = -(t + e) * A.eval t := by
    rw [show L = sourceTriple (-e) F.a F.b by rfl, sourceTriple_eval, hA]
    ring
  have heq (t : ℝ) : (U.eval t) ^ 2 - D.eval t * V.eval t =
      (A.eval t) ^ 2 * ((t + d) * (t + e)) := by
    have h := congrArg (eval t) E.spectrum_difference
    rw [hshape, eval_sub, eval_pow, eval_mul] at h
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C] at h
    exact h
  have hU₁ : 0 < U.eval E.c₁ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos (sub_pos.mpr E.first_gap.2) (sub_pos.mpr h₁v))
      (sub_pos.mpr (h₁v.trans (h₃v.trans h₃w)))
  have hU₂ : 0 < U.eval E.c₂ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (F.upper_order.trans h₂v))
      (sub_neg.mpr h₂v)) (sub_pos.mpr h₂w)
  have hU₃ : 0 < U.eval E.c₃ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (F.upper_order.trans h₃v))
      (sub_neg.mpr h₃v)) (sub_pos.mpr h₃w)
  have apos {t : ℝ} (ht : t < F.a) : 0 < A.eval t := by
    rw [hA]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans F.lower_order))
  have ha₃ : 0 < A.eval E.c₃ := by
    rw [hA]
    exact mul_pos (sub_pos.mpr (F.lower_order.trans h₃b)) (sub_pos.mpr h₃b)
  have hzero {t : ℝ} (ht : 0 < t) (hU : 0 < U.eval t) (ha : 0 < A.eval t)
      (hc : D.eval t = 0) : U.eval t + R t * L.eval t = 0 := by
    have hs := heq t
    rw [hc, zero_mul, sub_zero] at hs
    have hs' : (t + e) * (U.eval t) ^ 2 = (t + d) * (L.eval t) ^ 2 := by
      rw [hL, hs]
      ring
    refine sqrt_contact_sum_zero (add_pos_of_pos_of_nonneg ht he)
      (add_pos_of_pos_of_nonneg ht hd) hU ?_ hs'
    rw [hL]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (add_pos_of_pos_of_nonneg ht he)) ha
  have h₁ := hzero hc₁ hU₁ (apos h₁a) (by simp [D, reference, sourceTriple_eval])
  have h₂ := hzero (hv.trans h₂v) hU₂ (apos h₂a) (by simp [D, reference, sourceTriple_eval])
  have h₃ := hzero (hv.trans h₃v) hU₃ ha₃ (by simp [D, reference, sourceTriple_eval])
  have hi := direct_sqrt_four_point_bound (x₁ := F.u) (x₂ := F.v) (x₃ := w)
    he hed (by simp : 0 ≤ -e + e) (add_nonneg ha.le he) (add_nonneg hb.le he)
    hc₁ h₁v h₂v (h₂a.trans (F.lower_order.trans h₃b))
    (by simpa only [L, U, upper, R, sourceTriple_eval, mul_assoc] using And.intro h₁ (And.intro h₂ h₃))
  have hi' : 2 ≤ (U.eval F.v + R F.v * L.eval F.v) / D.eval F.v := by
    simpa only [L, U, upper, D, reference, R, sourceTriple_eval, mul_assoc] using hi
  have hvD : D.eval F.v < 0 := by
    rw [show D = sourceTriple E.c₁ E.c₂ E.c₃ by rfl, sourceTriple_eval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h₁v) (sub_pos.mpr h₂v))
      (sub_pos.mpr h₃v)
  have hvU : U.eval F.v = 0 := by simp [U, upper, sourceTriple_eval]
  have hvA := apos F.contact_gap
  let q := Real.sqrt ((F.v + d) * (F.v + e))
  have hve := add_pos_of_pos_of_nonneg hv he
  have hvd := add_pos_of_pos_of_nonneg hv hd
  have hq : 0 < q := Real.sqrt_pos.mpr (mul_pos hvd hve)
  have hq₂ : q ^ 2 = (F.v + d) * (F.v + e) := Real.sq_sqrt (mul_pos hvd hve).le
  have hr : R F.v * (F.v + e) = q := by
    unfold R q
    rw [Real.sqrt_div hvd.le, Real.sqrt_mul hvd.le]
    have hs := Real.sqrt_pos.mpr hve
    field_simp [hs.ne']
    simp [Real.sq_sqrt hve.le, ← pow_two]
  have hbd : 2 * (-D.eval F.v) ≤ q * A.eval F.v := by
    have h := (le_div_iff_of_neg hvD).mp hi'
    rw [hvU, zero_add, hL] at h
    have hh : R F.v * (-(F.v + e) * A.eval F.v) = -(q * A.eval F.v) := by
      rw [← hr]
      ring
    rw [hh] at h
    linarith only [h]
  have hvEq : (-D.eval F.v) * (V.eval F.v / A.eval F.v) = A.eval F.v * q ^ 2 := by
    have hs := heq F.v
    rw [hvU, zero_pow (by decide : 2 ≠ 0), zero_sub, ← hq₂] at hs
    field_simp [hvA.ne']
    linear_combination hs
  have hn : 2 * q ≤ V.eval F.v / A.eval F.v := by
    apply le_of_mul_le_mul_left ?_ (neg_pos.mpr hvD)
    rw [hvEq]
    have h := mul_le_mul_of_nonneg_right hbd hq.le
    linarith only [h]
  have hvq : F.v ≤ q := by
    apply (sq_le_sq₀ hv.le hq.le).mp
    rw [hq₂]
    nlinarith only [mul_nonneg hv.le hd, mul_nonneg hv.le he, mul_nonneg hd he]
  have hD₀ : 0 < D.eval 0 := by
    rw [show D = sourceTriple E.c₁ E.c₂ E.c₃ by rfl, sourceTriple_eval]
    simp only [sub_zero]
    exact mul_pos (mul_pos hc₁ (hv.trans h₂v)) (hv.trans h₃v)
  have ha₀ : 0 < A.eval 0 := apos ha
  have hfee : 0 ≤ A.eval 0 * E.H.eval 0 / D.eval 0 :=
    div_nonneg (mul_nonneg ha₀.le (E.residual_nonneg 0 le_rfl)) hD₀.le
  have hh := E.head_cost_normalized
  change V.eval F.v / A.eval F.v + A.eval 0 * E.H.eval 0 / D.eval 0 < F.v at hh
  linarith only [hh, hfee, hv, hvq, hn]

end SPR.N7.DirectFiveGeometry.ReducedChart
