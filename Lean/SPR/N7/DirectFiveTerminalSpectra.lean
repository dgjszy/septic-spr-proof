import SPR.N7.DirectFiveTerminal

/-!
# Polynomial spectra at a terminal configuration

The transported spectral values come from ordinary real polynomials.
For the direct chart's quadratic width, the two spectra are monic of
degree seven. At zero shift both spectra divide by the physical
frequency-squared coordinate, and weak positivity survives at zero.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial Set Filter

variable (F : DirectFiveGeometry)

/-- The three squared upper contact factors. -/
noncomputable def upperSquares (w : ℝ) : ℝ[X] :=
  (X - C F.u) ^ 2 * (X - C F.v) ^ 2 * (X - C w) ^ 2

/-- The saturated upper spectrum at the given outer parameters. -/
noncomputable def upperPolynomial (w β : ℝ) : ℝ[X] :=
  (X + C β) * F.upperSquares w

/-- The lower spectrum after subtracting the exact width difference. -/
noncomputable def lowerPolynomial (w β : ℝ) : ℝ[X] :=
  F.upperPolynomial w β - X * F.width * F.jets.curve w β

/-- The lower polynomial evaluates to the same value used throughout
the fixed-head transport. -/
theorem lowerPolynomial_eval (w β t : ℝ) :
    (F.lowerPolynomial w β).eval t = F.lowerValue w β t := by
  simp only [lowerPolynomial, upperPolynomial, upperSquares, lowerValue,
    DirectFiveJets.outer, earlyProduct, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C]
  ring

private theorem upperSquares_monic (w : ℝ) : (F.upperSquares w).Monic :=
  (((monic_X_sub_C F.u).pow 2).mul ((monic_X_sub_C F.v).pow 2)).mul ((monic_X_sub_C w).pow 2)

private theorem upperSquares_degree (w : ℝ) : (F.upperSquares w).natDegree = 6 := by
  unfold upperSquares
  rw [(((monic_X_sub_C F.u).pow 2).mul ((monic_X_sub_C F.v).pow 2)).natDegree_mul
      ((monic_X_sub_C w).pow 2),
    ((monic_X_sub_C F.u).pow 2).natDegree_mul ((monic_X_sub_C F.v).pow 2)]
  simp [natDegree_pow]

private theorem curve_degree (w β : ℝ) : (F.jets.curve w β).natDegree ≤ 3 :=
  directHermite_degree _ _ _ _ _ _

/-- The physical saturated upper spectrum is monic of degree seven. -/
theorem upperPolynomial_shape (w β : ℝ) :
    (F.upperPolynomial w β).Monic ∧ (F.upperPolynomial w β).natDegree = 7 := by
  refine ⟨(monic_X_add_C β).mul (F.upperSquares_monic w), ?_⟩
  unfold upperPolynomial
  rw [(monic_X_add_C β).natDegree_mul (F.upperSquares_monic w), natDegree_X_add_C,
    F.upperSquares_degree]

/-- A quadratic or lower ordinary width leaves the monic degree-seven
leading term of the lower spectrum. -/
theorem lowerPolynomial_shape (hd : F.width.natDegree ≤ 2) (w β : ℝ) :
    (F.lowerPolynomial w β).Monic ∧ (F.lowerPolynomial w β).natDegree = 7 := by
  have hW : (X * F.width * F.jets.curve w β).natDegree ≤ 6 := by
    have hx : (X * F.width).natDegree ≤ 3 :=
      natDegree_mul_le.trans (by simpa only [natDegree_X] using Nat.add_le_add_left hd 1)
    exact natDegree_mul_le.trans (Nat.add_le_add hx (F.curve_degree w β))
  obtain ⟨hm, he⟩ := F.upperPolynomial_shape w β
  have hn : (F.upperPolynomial w β) ≠ 0 := hm.ne_zero
  have hnlt : (X * F.width * F.jets.curve w β).natDegree < (F.upperPolynomial w β).natDegree := by
    omega
  have hlt : (X * F.width * F.jets.curve w β).degree < (F.upperPolynomial w β).degree := by
    exact (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnlt)).trans_eq
      (degree_eq_natDegree hn).symm
  exact ⟨hm.sub_of_left hlt, (natDegree_sub_eq_left_of_natDegree_lt hnlt).trans he⟩

/-- The two lower contact values are zeros of the same transported
lower polynomial. -/
theorem lowerPolynomial_contacts (w β : ℝ) :
    (F.lowerPolynomial w β).eval F.a = 0 ∧ (F.lowerPolynomial w β).eval F.b = 0 := by
  let g (t : ℝ) := (w - t) ^ 2 * ((t + β) * fiveBase F.width F.u F.v t)
  have ha : 0 < F.a := F.head_pos.trans (F.head_before.trans (F.upper_order.trans F.contact_gap))
  have hb := ha.trans F.lower_order
  have haV := (mul_pos ha (F.width_pos _ ha)).ne'
  have hbV := (mul_pos hb (F.width_pos _ hb)).ne'
  have h : F.jets.curve w β = directHermite F.a F.b (g F.a) (g F.b)
      (deriv g F.a) (deriv g F.b) := directFiveBaseJets_curve_eq haV hbV w β
  obtain ⟨ha', _, hb', _⟩ := directHermite_jets F.lower_order.ne (g F.a) (g F.b)
    (deriv g F.a) (deriv g F.b)
  have he {t : ℝ} (ht : t * F.width.eval t ≠ 0) (hv : (F.jets.curve w β).eval t = g t) :
      (F.lowerPolynomial w β).eval t = 0 := by
    rw [F.lowerPolynomial_eval, lowerValue, hv]
    unfold g fiveBase DirectFiveJets.outer earlyProduct
    field_simp [left_ne_zero_of_mul ht, right_ne_zero_of_mul ht]
    ring
  exact ⟨he haV (by rwa [h]), he hbV (by rwa [h])⟩

/-- At zero shift, the upper and lower spectra share the factor `X`
and the reduced lower polynomial has the exact ordinary-width difference. -/
theorem zero_shift_factor (w : ℝ) :
    F.upperPolynomial w 0 = X * F.upperSquares w ∧
      F.lowerPolynomial w 0 = X * (F.upperSquares w - F.width * F.jets.curve w 0) := by
  simp only [lowerPolynomial, upperPolynomial, map_zero, add_zero, mul_sub, mul_assoc, and_self]

/-- At a zero-shift terminal point, the reduced lower spectrum is weakly
nonnegative on the complete closed positive axis. -/
theorem Terminal.reduced_lower_nonneg {p w₀ : ℝ} (T : F.Terminal p w₀)
    (hβ : T.shift = 0) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (F.upperSquares T.w - F.width * F.jets.curve T.w 0).eval t := by
  let L := F.upperSquares T.w - F.width * F.jets.curve T.w 0
  have hpos {u : ℝ} (hu : 0 < u) : 0 ≤ L.eval u := by
    have h := T.lower_nonneg u hu.le
    rw [hβ, ← F.lowerPolynomial_eval, (F.zero_shift_factor T.w).2, eval_mul, eval_X] at h
    by_contra! hneg
    exact h.not_gt (mul_neg_of_pos_of_neg hu hneg)
  rcases eq_or_lt_of_le ht with he | hlt
  · rw [← he]
    apply ge_of_tendsto (L.continuous.continuousAt.continuousWithinAt
      (s := Ioi (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hpos hu
  · exact hpos hlt

end SPR.N7.DirectFiveGeometry
