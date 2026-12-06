import SPR.N7.DirectFiveTerminalSpectra
import SPR.N7.EightTailSaturation

/-!
# Residual polynomials at the two direct terminal faces

A positive-shift exit has a third lower contact and hence a negative
simple outer factor. At zero shift the remaining lower factor is
monic quadratic, weakly nonnegative on the closed positive axis.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial Set SPR.General

variable (F : DirectFiveGeometry)

private theorem lowerFactor_monic : F.jets.doubleContact.Monic :=
  (monic_X_sub_C F.a).mul (monic_X_sub_C F.b)

private theorem lowerFactor_degree : F.jets.doubleContact.natDegree = 2 := by
  change ((X - C F.a) * (X - C F.b)).natDegree = 2
  rw [(monic_X_sub_C F.a).natDegree_mul (monic_X_sub_C F.b)]
  simp

private theorem lowerFactor_eval (t : ℝ) :
    F.jets.doubleContact.eval t = (t - F.a) * (t - F.b) := by
  simp only [DirectFiveJets.doubleContact, jets, directFiveBaseJets, eval_mul, eval_sub,
    eval_X, eval_C]

/-- A positive-shift terminal spectrum has three squared lower
contacts and an outer factor with strictly negative root. -/
theorem Terminal.positive_shift_saturated {p w₀ : ℝ} (T : F.Terminal p w₀)
    (hwidth : F.width.natDegree ≤ 2) (hshift : 0 < T.shift) :
    ∃ x ∈ Ioo (0 : ℝ) F.f, ∃ α > 0,
      F.lowerPolynomial T.w T.shift =
        F.jets.doubleContact ^ 2 * ((X + C α) * (X - C x) ^ 2) := by
  let L := F.lowerPolynomial T.w T.shift
  have ha := F.head_pos.trans (F.head_before.trans (F.upper_order.trans F.contact_gap))
  have hw := ha.trans (F.lower_order.trans T.last_after)
  have hu := F.head_pos.trans F.head_before
  have hv := hu.trans F.upper_order
  have hL₀ : 0 < L.eval 0 := by
    rw [show L = F.lowerPolynomial T.w T.shift by rfl, F.lowerPolynomial_eval]
    simp only [lowerValue, DirectFiveJets.outer, earlyProduct, sub_zero, zero_add,
      zero_sub, zero_mul]
    exact mul_pos (mul_pos (sq_pos_of_pos hw) hshift)
      (sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu.ne') (neg_ne_zero.mpr hv.ne')))
  have hweak (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t := by
    rw [show L = F.lowerPolynomial T.w T.shift by rfl, F.lowerPolynomial_eval]
    exact T.lower_nonneg t ht
  obtain ⟨hm, hd⟩ := F.lowerPolynomial_shape hwidth T.w T.shift
  obtain ⟨hLa, hLb⟩ := F.lowerPolynomial_contacts T.w T.shift
  obtain ⟨H, hHm, hHd, hH₀, hHweak, hH⟩ :=
    eightTail_two_contact_residual hm hd hL₀ hweak ha F.lower_order hLa hLb
  change L = F.jets.doubleContact ^ 2 * H at hH
  obtain ⟨x, hx, hzero⟩ := T.stopped.resolve_left hshift.ne'
  have hxA := hx.2.trans (F.head_before.trans (F.upper_order.trans F.contact_gap))
  have hA : F.jets.doubleContact.eval x ≠ 0 := by
    rw [F.lowerFactor_eval]
    exact mul_ne_zero (sub_ne_zero.mpr hxA.ne) (sub_ne_zero.mpr (hxA.trans F.lower_order).ne)
  have hLx : L.eval x = 0 := (F.lowerPolynomial_eval T.w T.shift x).trans hzero
  rw [hH, eval_mul, eval_pow] at hLx
  have hHx := (mul_eq_zero.mp hLx).resolve_left (pow_ne_zero _ hA)
  obtain ⟨Q, hQ⟩ := sq_dvd_of_nonnegative_contact hx.1 hHweak hHx
  have hX := (monic_X_sub_C x).pow 2
  have hXdeg : ((X - C x) ^ 2).natDegree = 2 := by simp [natDegree_pow]
  have hQn : Q ≠ 0 := fun h ↦ hHm.ne_zero (by simp [hQ, h])
  have hQd : Q.natDegree = 1 := by
    rw [hQ, hX.natDegree_mul' hQn, hXdeg] at hHd
    omega
  have hQm : Q.Monic := by
    rw [Monic, hQ, leadingCoeff_mul, hX.leadingCoeff, one_mul] at hHm
    exact hHm
  have hQ₀ : 0 < Q.coeff 0 := by
    rw [hQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← coeff_zero_eq_eval_zero] at hH₀
    exact pos_of_mul_pos_right hH₀ (sq_nonneg _)
  refine ⟨x, hx, Q.coeff 0, hQ₀, ?_⟩
  change L = _
  rw [hH, hQ]
  conv_lhs => rw [hQm.eq_X_add_C hQd]
  rw [mul_comm ((X - C x) ^ 2)]

/-- The reduced lower polynomial for the zero-shift face. -/
noncomputable def zeroShiftLower (w : ℝ) : ℝ[X] :=
  F.upperSquares w - F.width * F.jets.curve w 0

/-- The zero-shift reduced lower polynomial has the two fixed double
contacts and a weak nonnegative quadratic residual. Its constant
term is allowed to vanish. -/
theorem Terminal.zero_shift_quadratic {p w₀ : ℝ} (T : F.Terminal p w₀)
    (hwidth : F.width.natDegree ≤ 2) (hshift : T.shift = 0) :
    ∃ H : ℝ[X], H.Monic ∧ H.natDegree = 2 ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ H.eval t) ∧
      F.zeroShiftLower T.w = F.jets.doubleContact ^ 2 * H := by
  let L := F.zeroShiftLower T.w
  have hform : F.lowerPolynomial T.w 0 = X * L := (F.zero_shift_factor T.w).2
  obtain ⟨hm, hd⟩ := F.lowerPolynomial_shape hwidth T.w 0
  have hLn : L ≠ 0 := fun h ↦ hm.ne_zero (by simp [hform, h])
  have hLm : L.Monic := by
    rw [Monic, hform, leadingCoeff_mul, monic_X.leadingCoeff, one_mul] at hm
    exact hm
  have hLd : L.natDegree = 6 := by
    rw [hform, monic_X.natDegree_mul' hLn, natDegree_X] at hd
    omega
  have ha := F.head_pos.trans (F.head_before.trans (F.upper_order.trans F.contact_gap))
  have hb := ha.trans F.lower_order
  have hweak (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t := T.reduced_lower_nonneg F hshift t ht
  obtain ⟨hLa, hLb⟩ := F.lowerPolynomial_contacts T.w 0
  rw [hform, eval_mul, eval_X] at hLa hLb
  have hsA := sq_dvd_of_nonnegative_contact ha hweak ((mul_eq_zero.mp hLa).resolve_left ha.ne')
  have hsB := sq_dvd_of_nonnegative_contact hb hweak ((mul_eq_zero.mp hLb).resolve_left hb.ne')
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr F.lower_order.ne).isUnit
  have hDvd : F.jets.doubleContact ^ 2 ∣ L := by
    change ((X - C F.a) * (X - C F.b)) ^ 2 ∣ L
    rw [mul_pow]
    exact hcop.pow.mul_dvd hsA hsB
  obtain ⟨H, hH⟩ := hDvd
  have hG := (F.lowerFactor_monic).pow 2
  have hHn : H ≠ 0 := fun h ↦ hLn (by simp [hH, h])
  have hHd : H.natDegree = 2 := by
    rw [hH, hG.natDegree_mul' hHn, natDegree_pow, F.lowerFactor_degree] at hLd
    omega
  have hHm : H.Monic := by
    rw [Monic, hH, leadingCoeff_mul, hG.leadingCoeff, one_mul] at hLm
    exact hLm
  refine ⟨H, hHm, hHd, ?_, hH⟩
  intro t ht
  by_contra! hneg
  have hnear := H.continuous.continuousAt.eventually_lt continuousAt_const hneg
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hnear
  have hi : (Ioo t (t + ε)).Infinite := Ioo_infinite (lt_add_of_pos_right t hε)
  obtain ⟨s, ⟨hs, hsε⟩, hsab⟩ := hi.exists_notMem_finset {F.a, F.b}
  have hne : s ≠ F.a ∧ s ≠ F.b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hsab
  have hdist : dist s t < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs)]
    linarith
  have hLs := hweak s (ht.trans hs.le)
  rw [hH, eval_mul, eval_pow, F.lowerFactor_eval] at hLs
  exact hLs.not_gt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr hne.1) (sub_ne_zero.mpr hne.2))) (he hdist))

end SPR.N7.DirectFiveGeometry
