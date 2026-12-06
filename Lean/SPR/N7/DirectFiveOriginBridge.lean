import SPR.N7.DirectFiveOriginPrice
import SPR.N7.DirectFiveTerminalResiduals
import SPR.N7.DirectFiveTransportPrices

/-!
# The exact reduced head inequality at zero shift

The physical head slack controls the degree-four numerator `A H`.
The three positive reference poles and the same ordinary width then
give the strict head price at the actual origin, including when the
quadratic residual itself vanishes there.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial Set

variable (F : DirectFiveGeometry)

/-- On the zero-shift face the full head charge remains strict at the
physical origin, for the same monic quadratic residual and reference
poles as in the transported spectrum. -/
theorem Terminal.zero_shift_origin_head {p w₀ : ℝ} (T : F.Terminal p w₀)
    (hp : 0 < p) (hwidth : F.width.natDegree ≤ 2) (hβ : T.shift = 0)
    (hHead : 0 < F.headSlack T.w T.shift) :
    ∃ H : ℝ[X], H.Monic ∧ H.natDegree = 2 ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ H.eval t) ∧
      F.zeroShiftLower T.w = F.jets.doubleContact ^ 2 * H ∧
      ∃ c₁ ∈ Ioo F.f F.u, ∃ c₂ ∈ Ioo F.v F.a, ∃ c₃ ∈ Ioo F.b T.w,
        let D := sourceTriple c₁ c₂ c₃
        let A := F.jets.doubleContact
        let k := F.jets.gain T.w 0
        F.jets.curve T.w 0 = C k * D ∧
          k * F.width.eval F.v / A.eval F.v + A.eval 0 * H.eval 0 / D.eval 0 < F.v := by
  let J := F.jets
  let A := J.doubleContact
  let W := F.width
  let k := J.gain T.w 0
  obtain ⟨H, hHm, hHd, hHw, hH⟩ := T.zero_shift_quadratic F hwidth hβ
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hg, he⟩ :=
    F.curve_factor hp T.last_after T.shift_nonneg T.head_level T.early_neg T.late_neg T.last_neg.le
  have hw := T.last_neg
  rw [hβ] at hg he hw hHead
  have hc₃w : c₃ < T.w := lt_of_le_of_ne hc₃.2 (by
    intro hz
    rw [he, hz, sub_self, mul_zero, mul_zero] at hw
    exact (lt_irrefl _ hw))
  let D := sourceTriple c₁ c₂ c₃
  have hk : 0 < k := hg
  have hP : J.curve T.w 0 = C k * D := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_C, show D = sourceTriple c₁ c₂ c₃ by rfl, sourceTriple_eval]
    exact he t
  let N := A * H
  have haM : A.Monic := (monic_X_sub_C F.a).mul (monic_X_sub_C F.b)
  have haD : A.natDegree = 2 := by
    change ((X - C F.a) * (X - C F.b)).natDegree = 2
    rw [(monic_X_sub_C F.a).natDegree_mul (monic_X_sub_C F.b)]
    simp
  have hnM : N.Monic := haM.mul hHm
  have hnD : N.natDegree = 4 := by
    change (A * H).natDegree = 4
    rw [haM.natDegree_mul hHm, haD, hHd]
  have hA (t : ℝ) : A.eval t = (t - F.a) * (t - F.b) := by
    simp only [A, J, DirectFiveJets.doubleContact, jets, directFiveBaseJets,
      eval_mul, eval_sub, eval_C, eval_X]
  have hposA {t : ℝ} (ht : t < F.a) : 0 < A.eval t := by
    rw [hA]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans F.lower_order))
  have hQ (t : ℝ) : (A.eval t) ^ 2 * H.eval t =
      (F.upperSquares T.w).eval t - W.eval t * (k * D.eval t) := by
    have h := congrArg (eval t) hH
    simp only [zeroShiftLower, eval_sub, eval_pow, eval_mul] at h
    change (F.upperSquares T.w).eval t - W.eval t * (J.curve T.w 0).eval t =
      (A.eval t) ^ 2 * H.eval t at h
    rw [hP, eval_mul, eval_C] at h
    exact h.symm
  have hQpos {t : ℝ} (hu : t ≠ F.u) (hv : t ≠ F.v) (hw : t ≠ T.w) :
      0 < (F.upperSquares T.w).eval t := by
    simp only [upperSquares, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
  have hNpos {t : ℝ} (ht : t < F.a) (hDt : D.eval t = 0)
      (hu : t ≠ F.u) (hv : t ≠ F.v) (hw : t ≠ T.w) :
      0 < N.eval t := by
    have hs := hQ t
    rw [hDt, mul_zero, mul_zero, sub_zero] at hs
    have hq := hQpos hu hv hw
    rw [← hs] at hq
    have hHpos : 0 < H.eval t := pos_of_mul_pos_right hq (sq_nonneg _)
    change 0 < (A * H).eval t
    rw [eval_mul]
    exact mul_pos (hposA ht) hHpos
  have h₁v := hc₁.2.trans F.upper_order
  have h₁a := h₁v.trans F.contact_gap
  have h₂w := hc₂.2.trans (F.lower_order.trans T.last_after)
  have h₁w := h₁a.trans (F.lower_order.trans T.last_after)
  have hn₁ := hNpos h₁a (by simp [D, sourceTriple_eval]) hc₁.2.ne h₁v.ne h₁w.ne
  have hn₂ := hNpos hc₂.2 (by simp [D, sourceTriple_eval])
    (F.upper_order.trans hc₂.1).ne' hc₂.1.ne' h₂w.ne
  have hfA := hposA (F.head_before.trans (F.upper_order.trans F.contact_gap))
  have hvA := hposA F.contact_gap
  have hfD : 0 < D.eval F.f := by
    rw [show D = sourceTriple c₁ c₂ c₃ by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos (sub_pos.mpr hc₁.1) (sub_pos.mpr
      (F.head_before.trans (F.upper_order.trans hc₂.1))))
      (sub_pos.mpr (F.head_before.trans (F.upper_order.trans (F.contact_gap.trans
        (F.lower_order.trans hc₃.1)))))
  have hvD : D.eval F.v < 0 := by
    rw [show D = sourceTriple c₁ c₂ c₃ by rfl, sourceTriple_eval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h₁v)
      (sub_pos.mpr hc₂.1)) (sub_pos.mpr (F.contact_gap.trans (F.lower_order.trans hc₃.1)))
  have hV : N.eval F.v / D.eval F.v = -(k * W.eval F.v / A.eval F.v) := by
    have hs := hQ F.v
    have hzero : (F.upperSquares T.w).eval F.v = 0 := by simp [upperSquares]
    rw [hzero] at hs
    change (A * H).eval F.v / D.eval F.v = _
    rw [eval_mul]
    field_simp [hvA.ne', hvD.ne]
    linear_combination hs
  have hL : F.lowerValue T.w 0 F.f = F.f * ((A.eval F.f) ^ 2 * H.eval F.f) := by
    rw [← F.lowerPolynomial_eval, (F.zero_shift_factor T.w).2]
    change (X * F.zeroShiftLower T.w).eval F.f = _
    rw [hH, eval_mul, eval_X, eval_mul, eval_pow]
  have hcharge :
      F.lowerValue T.w 0 F.f / ((F.f * (J.curve T.w 0).eval F.f / k) * A.eval F.f) =
        N.eval F.f / D.eval F.f := by
    rw [hL, hP, eval_mul, eval_C, show N.eval F.f = A.eval F.f * H.eval F.f from eval_mul]
    field_simp [hk.ne', F.head_pos.ne', hfA.ne', hfD.ne']
  have htop : W.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hwidth.trans_lt (by decide))
  have hTest : F.v - F.f > -(N.eval F.v / D.eval F.v) + N.eval F.f / D.eval F.f := by
    change 0 < (1 + k * W.coeff 3) * (F.v - F.f) - k * W.eval F.v / A.eval F.v -
      F.lowerValue T.w 0 F.f /
        ((F.f * (J.curve T.w 0).eval F.f / k) * A.eval F.f) at hHead
    rw [htop, mul_zero, add_zero, one_mul, hcharge] at hHead
    rw [hV, neg_neg]
    linarith only [hHead]
  have herz := direct_three_pole_price_at_zero F.head_pos hc₁.1 h₁v hc₂.1
    (hc₂.2.trans (F.lower_order.trans hc₃.1)) hnM hnD hn₁ hn₂ hTest
  change F.v > -(N.eval F.v / D.eval F.v) + N.eval 0 / D.eval 0 at herz
  rw [hV, neg_neg, show N.eval 0 = A.eval 0 * H.eval 0 from eval_mul] at herz
  exact ⟨H, hHm, hHd, hHw, hH, c₁, hc₁, c₂, hc₂, c₃, ⟨hc₃.1, hc₃w⟩, hP, herz⟩

end SPR.N7.DirectFiveGeometry
