import SPR.N7.BalancedRootCharts
import SPR.N7.TwoPoleCornerExclusion

/-!
# A sextic reference on the one-end chart

The source has three roots on each parity axis. The sextic reference has
two odd roots. Strict signs at the last two reference roots connect
the actual corner spectra to the one-end contradiction.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

noncomputable section

/-- Both spectra of the same odd end enforce a strict odd-axis sign at
the last even reference root. The even width is evaluated at this root. -/
theorem twoPole_source_odd_pos_at_last_even {p P Q M W : ℝ[X]}
    (R : AxisRoots 6 p) {r : ℝ} (hr : 0 < r) (hBe : evenAxis p ≠ 0)
    (hBo : oddAxis p = C r * ((C (R.odd 0) - X) * (C (R.odd 1) - X)))
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnM : ∀ t, 0 ≤ t → 0 ≤ M.eval t)
    (hQeval : ∀ t, 0 ≤ t → Q.eval t = (evenAxis p).eval t * (evenAxis P).eval t +
      t * (oddAxis p).eval t * (oddAxis P).eval t)
    (hep : ∀ t, 0 ≤ t → Q.eval t = M.eval t + (evenAxis p).eval t * W.eval t)
    (hWp : 0 < W.eval (R.even 2)) : 0 < (oddAxis P).eval (R.even 2) := by
  have hz : (evenAxis p).eval (R.even 2) = 0 := by
    rw [R.even_factor, eval_mul, eval_C, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3))]
    · exact mul_zero _
    · simp
  have hder : (evenAxis p).derivative.eval (R.even 2) ≠ 0 := by
    rw [derivative_at_node R.even_factor]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hBe)
      (nodeOmit_eval_ne_zero R.even_order.injective 2)
  have hp := upper_spectrum_pos_at_simple_width_gate (R.even_pos 2) hz hder hnM hnQ hep hWp
  rw [hQeval _ (R.even_pos 2).le, hz, zero_mul, zero_add] at hp
  have hc₂r₃ : R.odd 1 < R.even 2 := R.odd_before_even 1 2 (by decide)
  have hc₁r₃ : R.odd 0 < R.even 2 := (R.odd_order (by decide : (0 : Fin 2) < 1)).trans hc₂r₃
  have hc : 0 < (oddAxis p).eval (R.even 2) := by
    rw [hBo]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    exact mul_pos hr (mul_pos_of_neg_of_neg (sub_neg.mpr hc₁r₃) (sub_neg.mpr hc₂r₃))
  exact pos_of_mul_pos_right hp (mul_pos (R.even_pos 2) hc).le

/-- Positivity of the source odd triple forces its middle root below a
sample that already lies above the first root. -/
theorem middle_source_odd_before_of_pos {P : ℝ[X]} (F : AxisRoots 7 P) {Z t : ℝ}
    (hZ : 0 < Z) (hFo : oddAxis P = C Z * sourceTriple (F.odd 0) (F.odd 1) (F.odd 2))
    (h₀ : F.odd 0 < t) (hp : 0 < (oddAxis P).eval t) : F.odd 1 < t := by
  rw [hFo, eval_mul, eval_C, sourceTriple_eval] at hp
  have hrest : (F.odd 1 - t) * (F.odd 2 - t) < 0 := by
    rw [mul_assoc] at hp
    exact neg_of_mul_pos_right (pos_of_mul_pos_right hp hZ.le) (sub_neg.mpr h₀).le
  by_contra! h
  exact hrest.not_ge (mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (h.trans (F.odd_order (by decide : (1 : Fin 3) < 2)).le)))

set_option maxHeartbeats 1400000 in
-- The two strict spectral gates use polynomial derivative and residue identities.
/-- The sextic reference on the E05 chart preserves both positive axis scales. -/
theorem twoPole_exclusion_of_root_charts {p P Q L M U V W : ℝ[X]}
    (R : AxisRoots 6 p) (F : AxisRoots 7 P) {a b u v e f j s r S Z : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hS : 0 < S) (hZ : 0 < Z)
    (hBe : evenAxis p = C s * sourceTriple (R.even 0) (R.even 1) (R.even 2))
    (hBo : oddAxis p = C r * ((C (R.odd 0) - X) * (C (R.odd 1) - X)))
    (hFe : evenAxis P = C S * sourceTriple (F.even 0) (F.even 1) (F.even 2))
    (hFo : oddAxis P = C Z * sourceTriple (F.odd 0) (F.odd 1) (F.odd 2))
    (hra : R.even 0 < a) (haf : a < F.even 0) (hfb : F.even 0 < b) (hbc : b < R.odd 0)
    (hcu : R.odd 0 < u) (huf : u < F.even 1) (hfv : F.even 1 < v) (hvr : v < R.even 1)
    (hui : u < F.odd 0) (hiv : F.odd 0 < v) (hre : R.even 1 < e)
    (hek : e < F.odd 1) (hkf : F.odd 1 < f) (hfc : f < R.odd 1)
    (hcj : R.odd 1 < j) (hjr : j < R.even 2)
    (hQdeg : Q.natDegree ≤ 6) (hQlead : Q.coeff 6 = s * S - r * Z) (hQ₀ : 0 < Q.eval 0)
    (hLa : L.eval a = 0) (hLb : L.eval b = 0) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hMe : M.eval e = 0) (hMf : M.eval f = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hnM : ∀ t, 0 ≤ t → 0 ≤ M.eval t)
    (hQeval : ∀ t, 0 ≤ t → Q.eval t = (evenAxis p).eval t * (evenAxis P).eval t +
      t * (oddAxis p).eval t * (oddAxis P).eval t)
    (hMeval : ∀ t, 0 ≤ t → M.eval t = (evenAxis p).eval t * U.eval t +
      t * (oddAxis p).eval t * (oddAxis P).eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (twoPoleReference (R.odd 0) (R.odd 1)).eval t * V.eval t)
    (hep : ∀ t, 0 ≤ t → Q.eval t = M.eval t + (evenAxis p).eval t * W.eval t)
    (hVdeg : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i) (hVp : ∀ t, 0 < t → 0 < V.eval t)
    (hWp : ∀ t, 0 < t → 0 < W.eval t) (hUdeg : U.natDegree ≤ 3)
    (hU₀ : 0 < U.eval 0) (hUk : 0 < U.eval (F.odd 1)) (hUj : 0 < U.eval j) : False := by
  let A := twoPoleReference (R.odd 0) (R.odd 1)
  have hA (t : ℝ) : r * A.eval t = t * (oddAxis p).eval t := by
    rw [twoPoleReference_eval, hBo]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    ring
  have hBeval (t : ℝ) : (evenAxis p).eval t =
      s * ((R.even 0 - t) * (R.even 1 - t) * (R.even 2 - t)) := by
    rw [hBe, eval_mul, eval_C, sourceTriple_eval]
  have hFeval (t : ℝ) : (evenAxis P).eval t =
      S * ((F.even 0 - t) * (F.even 1 - t) * (F.even 2 - t)) := by
    rw [hFe, eval_mul, eval_C, sourceTriple_eval]
  have hcis : R.odd 0 < R.odd 1 := R.odd_order (by decide : (0 : Fin 2) < 1)
  have hc₂r₃ : R.odd 1 < R.even 2 := R.odd_before_even 1 2 (by decide)
  have hlast : R.even 2 < F.odd 2 := by
    have hBn : evenAxis p ≠ 0 := by
      intro he
      have hh := hBeval 0
      rw [he, eval_zero] at hh
      have hpos := mul_pos hs (mul_pos (mul_pos (R.even_pos 0) (R.even_pos 1)) (R.even_pos 2))
      simp only [sub_zero] at hh
      exact hpos.ne' hh.symm
    have hp := twoPole_source_odd_pos_at_last_even R hr hBn hBo hnQ hnM hQeval hep
      (hWp _ (R.even_pos 2))
    rw [hFo, eval_mul, eval_C, sourceTriple_eval] at hp
    have hkk : F.odd 1 < R.even 2 := hkf.trans (hfc.trans hc₂r₃)
    have hik : F.odd 0 < R.even 2 :=
      (F.odd_order (by decide : (0 : Fin 3) < 1)).trans hkk
    exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right hp hZ.le)
      (mul_pos_of_neg_of_neg (sub_neg.mpr hik) (sub_neg.mpr hkk)).le)
  have hbreak (t : ℝ) (ht : 0 ≤ t) (hz : A.eval t * (oddAxis P).eval t = 0) :
      Q.eval t = (C (s * S) * sourceTriple (R.even 0) (R.even 1) (R.even 2)).eval t *
        (sourceTriple (F.even 0) (F.even 1) (F.even 2)).eval t := by
    rw [hQeval t ht, ← hA, mul_assoc, hz, mul_zero, add_zero, hBe, hFe]
    simp only [eval_mul, eval_C]
    ring
  have hzBound : R.odd 1 < F.even 2 := by
    have hz : A.eval (R.odd 1) = 0 := by rw [twoPoleReference_eval, sub_self, mul_zero]
    have hd : A.derivative.eval (R.odd 1) = R.odd 1 * (R.odd 1 - R.odd 0) := by
      simp [A, twoPoleReference, derivative_mul, derivative_sub]
      ring
    have hd' : A.derivative.eval (R.odd 1) ≠ 0 := by
      rw [hd]
      exact (mul_pos (R.odd_pos 1) (sub_pos.mpr hcis)).ne'
    have hp := upper_spectrum_pos_at_simple_width_gate (R.odd_pos 1) hz hd' hnL hnQ hdiff
      (hVp _ (R.odd_pos 1))
    rw [hQeval _ (R.odd_pos 1).le, ← hA, hz, mul_zero, zero_mul, add_zero] at hp
    have hB₁ : 0 < (evenAxis p).eval (R.odd 1) := by
      rw [hBeval]
      exact mul_pos hs (mul_pos (mul_pos_of_neg_of_neg
        (sub_neg.mpr (R.even_before_odd 0 1 (by decide)))
        (sub_neg.mpr (R.even_before_odd 1 1 (by decide)))) (sub_pos.mpr hc₂r₃))
    have hF := pos_of_mul_pos_right hp hB₁.le
    rw [hFeval, ← mul_assoc] at hF
    have hsecond : F.even 1 < R.odd 1 := hfv.trans (hvr.trans (R.even_before_odd 1 1 (by decide)))
    have hfirst : F.even 0 < R.odd 1 :=
      (F.even_order (by decide : (0 : Fin 3) < 1)).trans hsecond
    exact sub_pos.mp (pos_of_mul_pos_right hF (mul_pos hS
      (mul_pos_of_neg_of_neg (sub_neg.mpr hfirst) (sub_neg.mpr hsecond))).le)
  have hlate (t : ℝ) (ht : t ∈ ({e, f} : Set ℝ)) :
      s * ((t - R.even 0) * (t - R.even 1) * (R.even 2 - t)) * U.eval t -
        t * (t - R.odd 0) * (R.odd 1 - t) *
          ((r * Z) * ((t - F.odd 0) * (t - F.odd 1) * (F.odd 2 - t))) = 0 := by
    have ht' : t = e ∨ t = f := by simpa using ht
    have hMzero : M.eval t = 0 := ht'.elim (fun h ↦ h ▸ hMe) (fun h ↦ h ▸ hMf)
    have he₀ := (R.even_pos 1).trans hre
    have htpos : 0 ≤ t := ht'.elim (fun h ↦ h ▸ he₀.le) (fun h ↦ h ▸ (he₀.trans (hek.trans hkf)).le)
    have hh := hMeval t htpos
    rw [hMzero, hBeval, hBo, hFo] at hh
    simp only [eval_mul, eval_C, eval_sub, eval_X, sourceTriple_eval] at hh
    linarith only [hh]
  have hpoles (i : Fin 3) :
      let q := (![0, R.odd 0, R.odd 1] : Fin 3 → ℝ) i
      Q.eval q = (C (s * S) * sourceTriple (R.even 0) (R.even 1) (R.even 2)).eval q *
        (sourceTriple (F.even 0) (F.even 1) (F.even 2)).eval q := by
    fin_cases i
    · exact hbreak 0 le_rfl (by rw [twoPoleReference_eval]; simp)
    · exact hbreak _ (R.odd_pos 0).le (by rw [twoPoleReference_eval]; simp)
    · exact hbreak _ (R.odd_pos 1).le (by rw [twoPoleReference_eval]; simp)
  have hQk := hbreak (F.odd 1) (F.odd_pos 1).le (by
    rw [hFo, eval_mul, eval_C, sourceTriple_eval]
    simp)
  exact twoPole_exclusion_of_corner_spectra_and_late_contacts (R.even_pos 0) hra haf hfb hbc
    hcu huf hfv hvr hui hiv hre hek hkf hfc hcj hjr hlast hzBound (mul_pos hs hS) hs
    (mul_pos hr hZ) hQdeg hQlead hQ₀ hQu hQv hLa hLb hnQ hnL hdiff hVdeg hV
    (hVp a ((R.even_pos 0).trans hra)) hpoles hQk hUdeg hU₀ hUk hUj hlate

end

end SPR.N7
