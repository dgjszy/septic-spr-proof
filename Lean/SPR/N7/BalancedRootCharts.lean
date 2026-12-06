import SPR.N7.BalancedCornerExclusion
import SPR.N7.ProjectiveContactChart
import SPR.General.RadiusBound.AxisRoots

/-!
# Balanced contacts on two interlacing root charts

The reference and the common upper corner have positive scalar multiples
of the three root factors on each axis. The two weak spectral differences
force strict signs at reference roots. The resulting early and late data
fit the balanced corner contradiction in either frequency coordinate.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

noncomputable section

/-- The even axis is positive at the middle odd root on an interlacing chart. -/
theorem middle_odd_eval_even_pos {p : ℝ[X]} (R : AxisRoots 7 p) {s : ℝ} (hs : 0 < s)
    (he : (evenAxis p) = C s * sourceTriple (R.even 0) (R.even 1) (R.even 2)) :
    0 < (evenAxis p).eval (R.odd 1) := by
  rw [he, eval_mul, eval_C, sourceTriple_eval]
  exact mul_pos hs (mul_pos (mul_pos_of_neg_of_neg
    (sub_neg.mpr (R.even_before_odd 0 1 (by decide)))
    (sub_neg.mpr (R.even_before_odd 1 1 (by decide))))
    (sub_pos.mpr (R.odd_before_even 1 2 (by decide))))

set_option maxHeartbeats 1200000 in
/-- Contradiction for the balanced layout using the same actual corner spectra,
without a monicity assumption on the source or the reference in this coordinate. -/
theorem balanced_exclusion_of_root_charts {p P Q L M U V W : ℝ[X]}
    (R : AxisRoots 7 p) (F : AxisRoots 7 P) {a b u v e f j s r S Z : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hS : 0 < S) (hZ : 0 < Z)
    (hBe : evenAxis p = C s * sourceTriple (R.even 0) (R.even 1) (R.even 2))
    (hBo : oddAxis p = C r * sourceTriple (R.odd 0) (R.odd 1) (R.odd 2))
    (hFe : evenAxis P = C S * sourceTriple (F.even 0) (F.even 1) (F.even 2))
    (hFo : oddAxis P = C Z * sourceTriple (F.odd 0) (F.odd 1) (F.odd 2))
    (hra : R.even 0 < a) (haf : a < F.even 0) (hfb : F.even 0 < b) (hbc : b < R.odd 0)
    (hcu : R.odd 0 < u) (huf : u < F.even 1) (hfv : F.even 1 < v) (hvr : v < R.even 1)
    (hui : u < F.odd 0) (hiv : F.odd 0 < v) (hre : R.even 1 < e)
    (hek : e < F.odd 1) (hkf : F.odd 1 < f) (hfc : f < R.odd 1)
    (hcj : R.odd 1 < j) (hjr : j < R.even 2)
    (hQlead : 0 < Q.leadingCoeff) (hQdeg : Q.natDegree = 7) (hQ₀ : 0 < Q.eval 0)
    (hLa : L.eval a = 0) (hLb : L.eval b = 0) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hMe : M.eval e = 0) (hMf : M.eval f = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hnM : ∀ t, 0 ≤ t → 0 ≤ M.eval t)
    (hQeval : ∀ t, 0 ≤ t → Q.eval t = (evenAxis p).eval t * (evenAxis P).eval t +
      t * (oddAxis p).eval t * (oddAxis P).eval t)
    (hMeval : ∀ t, 0 ≤ t → M.eval t = (evenAxis p).eval t * U.eval t +
      t * (oddAxis p).eval t * (oddAxis P).eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic (R.odd 0) (R.odd 1) (R.odd 2)).eval t * V.eval t)
    (hep : ∀ t, 0 ≤ t → Q.eval t = M.eval t + (evenAxis p).eval t * W.eval t)
    (hVdeg : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i) (hVp : ∀ t, 0 < t → 0 < V.eval t)
    (hWp : ∀ t, 0 < t → 0 < W.eval t) (hUdeg : U.natDegree ≤ 3)
    (hU₀ : 0 < U.eval 0) (hUk : 0 < U.eval (F.odd 1)) (hUj : 0 < U.eval j) : False := by
  let A := referenceQuartic (R.odd 0) (R.odd 1) (R.odd 2)
  have hA (t : ℝ) : r * A.eval t = t * (oddAxis p).eval t := by
    rw [referenceQuartic_eval, hBo, eval_mul, eval_C, sourceTriple_eval]
    ring
  have hBeval (t : ℝ) : (evenAxis p).eval t =
      s * ((R.even 0 - t) * (R.even 1 - t) * (R.even 2 - t)) := by
    rw [hBe, eval_mul, eval_C, sourceTriple_eval]
  have hFeval (t : ℝ) : (evenAxis P).eval t =
      S * ((F.even 0 - t) * (F.even 1 - t) * (F.even 2 - t)) := by
    rw [hFe, eval_mul, eval_C, sourceTriple_eval]
  have hci : R.odd 1 < R.odd 2 := R.odd_order (by decide : (1 : Fin 3) < 2)
  have hcis : R.odd 0 < R.odd 1 := R.odd_order (by decide : (0 : Fin 3) < 1)
  have hc₂r₃ : R.odd 1 < R.even 2 := R.odd_before_even 1 2 (by decide)
  have hlast : R.even 2 < F.odd 2 := by
    have hz : (evenAxis p).eval (R.even 2) = 0 := by rw [hBeval]; simp
    have hBfactor : evenAxis p = C (evenAxis p).leadingCoeff * nodeProduct R.even := R.even_factor
    have hBn : evenAxis p ≠ 0 := by
      intro he
      have hh := hBeval 0
      rw [he, eval_zero] at hh
      have hpos := mul_pos hs (mul_pos (mul_pos (R.even_pos 0) (R.even_pos 1)) (R.even_pos 2))
      simp only [sub_zero] at hh
      exact hpos.ne' hh.symm
    have hder : (evenAxis p).derivative.eval (R.even 2) ≠ 0 := by
      rw [derivative_at_node hBfactor]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hBn)
        (nodeOmit_eval_ne_zero R.even_order.injective 2)
    have hp := upper_spectrum_pos_at_simple_width_gate (R.even_pos 2) hz hder hnM hnQ hep
      (hWp _ (R.even_pos 2))
    rw [hQeval _ (R.even_pos 2).le, hz, zero_mul, zero_add, hBo, hFo,
      eval_mul, eval_C, eval_mul, eval_C, sourceTriple_eval, sourceTriple_eval] at hp
    have hcpos : 0 < (R.odd 0 - R.even 2) * (R.odd 1 - R.even 2) * (R.odd 2 - R.even 2) :=
      mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (R.odd_before_even 0 2 (by decide)))
        (sub_neg.mpr (R.odd_before_even 1 2 (by decide))))
        (sub_pos.mpr (R.even_before_odd 2 2 (by decide)))
    have hik : F.odd 0 < R.even 2 :=
      (F.odd_order (by decide : (0 : Fin 3) < 1)).trans (hkf.trans (hfc.trans hc₂r₃))
    have hkk : F.odd 1 < R.even 2 := hkf.trans (hfc.trans hc₂r₃)
    have hspos := pos_of_mul_pos_right hp (mul_pos (R.even_pos 2) (mul_pos hr hcpos)).le
    exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right hspos hZ.le)
      (mul_pos_of_neg_of_neg (sub_neg.mpr hik) (sub_neg.mpr hkk)).le)
  have hbreak (t : ℝ) (ht : 0 ≤ t) (hz : A.eval t * (oddAxis P).eval t = 0) :
      Q.eval t = (C (s * S) * sourceTriple (R.even 0) (R.even 1) (R.even 2)).eval t *
        (sourceTriple (F.even 0) (F.even 1) (F.even 2)).eval t := by
    rw [hQeval t ht, ← hA, mul_assoc, hz, mul_zero, add_zero, hBe, hFe]
    simp only [eval_mul, eval_C]
    ring
  have hzBounds : R.odd 1 < F.even 2 ∧ F.even 2 < R.odd 2 := by
    have hmpos := upper_spectrum_pos_at_reference_middle (R.odd_pos 1) hcis hci hnL hnQ hdiff
      (hVp _ (R.odd_pos 1))
    have hz : A.eval (R.odd 2) = 0 := by rw [referenceQuartic_eval, sub_self, mul_zero]
    have hd : A.derivative.eval (R.odd 2) =
        R.odd 2 * (-(R.odd 0 - R.odd 2) * (R.odd 1 - R.odd 2)) := by
      simp [A, referenceQuartic, sourceTriple, derivative_mul, derivative_sub]
      ring
    have hd' : A.derivative.eval (R.odd 2) ≠ 0 := by
      rw [hd]
      exact mul_ne_zero (R.odd_pos 2).ne' (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr
        (hcis.trans hci).ne)) (sub_ne_zero.mpr hci.ne))
    have hlpos := upper_spectrum_pos_at_simple_width_gate (R.odd_pos 2) hz hd' hnL hnQ hdiff
      (hVp _ (R.odd_pos 2))
    have atOdd (j : Fin 3) : Q.eval (R.odd j) =
        (evenAxis p).eval (R.odd j) * (evenAxis P).eval (R.odd j) := by
      rw [hQeval _ (R.odd_pos j).le, hBo, eval_mul, eval_C, sourceTriple_eval]
      fin_cases j <;> simp
    rw [atOdd 1] at hmpos
    rw [atOdd 2] at hlpos
    have hB₁ := middle_odd_eval_even_pos R hs hBe
    have hB₂ : (evenAxis p).eval (R.odd 2) < 0 := by
      rw [hBeval]
      exact mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr (R.even_before_odd 0 2 (by decide))) (sub_neg.mpr (R.even_before_odd 1 2 (by decide))))
        (sub_neg.mpr (R.even_before_odd 2 2 (by decide))))
    have hmF := pos_of_mul_pos_right hmpos hB₁.le
    have hlF := neg_of_mul_pos_right hlpos hB₂.le
    rw [hFeval, ← mul_assoc] at hmF hlF
    have hsecond : F.even 1 < R.odd 1 := hfv.trans (hvr.trans (R.even_before_odd 1 1 (by decide)))
    have hprod {t : ℝ} (ht : R.odd 1 ≤ t) :
        0 < S * ((F.even 0 - t) * (F.even 1 - t)) :=
      mul_pos hS (mul_pos_of_neg_of_neg (sub_neg.mpr ((F.even_order (by decide : (0 : Fin 3) < 1)).trans
        (hsecond.trans_le ht))) (sub_neg.mpr (hsecond.trans_le ht)))
    exact ⟨sub_pos.mp (pos_of_mul_pos_right hmF (hprod le_rfl).le),
      sub_neg.mp (((mul_neg_iff.mp hlF).resolve_right fun hr ↦ (hprod hci.le).not_gt hr.1).2)⟩
  have hlate (t : ℝ) (ht : t ∈ ({e, f} : Set ℝ)) :
      s * ((t - R.even 0) * (t - R.even 1) * (R.even 2 - t)) * U.eval t -
        t * (t - R.odd 0) * (R.odd 1 - t) * (R.odd 2 - t) *
          ((r * Z) * ((t - F.odd 0) * (t - F.odd 1) * (F.odd 2 - t))) = 0 := by
    have ht' : t = e ∨ t = f := by simpa using ht
    have hMzero : M.eval t = 0 := ht'.elim (fun h ↦ h ▸ hMe) (fun h ↦ h ▸ hMf)
    have he₀ := (R.even_pos 1).trans hre
    have htpos : 0 ≤ t := ht'.elim (fun h ↦ h ▸ he₀.le) (fun h ↦ h ▸ (he₀.trans (hek.trans hkf)).le)
    have hh := hMeval t htpos
    rw [hMzero, hBeval, hBo, hFo, eval_mul, eval_C, eval_mul, eval_C,
      sourceTriple_eval, sourceTriple_eval] at hh
    linarith only [hh]
  have hpoles (i : Fin 4) :
      let q := (![0, R.odd 0, R.odd 1, R.odd 2] : Fin 4 → ℝ) i
      Q.eval q = (C (s * S) * sourceTriple (R.even 0) (R.even 1) (R.even 2)).eval q *
        (sourceTriple (F.even 0) (F.even 1) (F.even 2)).eval q := by
    fin_cases i
    · exact hbreak 0 le_rfl (by rw [referenceQuartic_eval]; simp)
    · exact hbreak _ (R.odd_pos 0).le (by rw [referenceQuartic_eval]; simp)
    · exact hbreak _ (R.odd_pos 1).le (by rw [referenceQuartic_eval]; simp)
    · exact hbreak _ (R.odd_pos 2).le (by rw [referenceQuartic_eval]; simp)
  have hQk := hbreak (F.odd 1) (F.odd_pos 1).le (by rw [hFo, eval_mul, eval_C, sourceTriple_eval]; simp)
  exact balanced_exclusion_of_corner_spectra_and_late_contacts (R.even_pos 0) hra haf hfb hbc hcu
    huf hfv hvr hui hiv hre hek hkf hfc hcj hjr (R.even_before_odd 2 2 (by decide)) hlast
    hzBounds.1 hzBounds.2 (mul_pos hs hS) hs (mul_pos hr hZ) hQlead hQdeg hQ₀ hQu hQv hLa hLb
    hnQ hnL hdiff hVdeg hV (hVp a ((R.even_pos 0).trans hra)) hpoles hQk hUdeg hU₀ hUk hUj hlate

end

end SPR.N7
