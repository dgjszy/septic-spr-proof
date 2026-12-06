import SPR.N7.EndFourHeightSecant
import SPR.N7.EndFourHeightShape
import SPR.N7.TwoExchangePrice

/-!
# A common source calculation for both physical endpoint charts

Only the actual even reference, the actual lower even polynomial, and
the values of their common late spectrum at the three reference poles
are used. The source scale may vary.
-/

namespace SPR.N7

open Polynomial

/-- The actual polynomial spectra give the shared price for either
physical chart, with the actual positive even-source scale. -/
theorem fourHeight_price_of_spectra {B F Q H : ℝ[X]} {u l j m v c s d f α : ℝ}
    (hu : 0 < u) (hul : u < l) (hlj : l < j) (hjm : j < m) (hmv : m < v)
    (hvc : v < c) (hcs : c < s) (hsd : s < d) (hf : 0 < f) (hα : 0 < α)
    (hB : B.natDegree ≤ 3) (hBu : B.eval u < 0) (hBl : 0 < B.eval l) (hBd : 0 < B.eval d)
    (hF : F = C α * sourceTriple f j s) (hQu : 0 < Q.eval u)
    (hQ : Q = ((X - C c) * (X - C d)) ^ 2 * H)
    (hQeval : ∀ t ∈ ({0, u, v} : Set ℝ), Q.eval t = B.eval t * F.eval t)
    (hH : ∀ t ≥ 0, 0 ≤ H.eval t) :
    let R := fourHeightRatio l m c d
    (v - u) * Real.sqrt (R 0 * H.eval 0) + v * Real.sqrt (R u * H.eval u) <
      u * Real.sqrt (R v * H.eval v) := by
  let R := fourHeightRatio l m c d
  let Z := fun t : ℝ ↦ R t * H.eval t
  have hlm := hlj.trans hjm
  have huv := hul.trans (hlm.trans hmv)
  have hv := hu.trans huv
  have hcd := hcs.trans hsd
  have hFu : F.eval u < 0 := by
    have h := hQu
    rw [hQeval u (by simp)] at h
    by_contra! hn
    have hp : 0 < B.eval u * F.eval u := h
    exact (not_le_of_gt hp) (mul_nonpos_of_nonpos_of_nonneg hBu.le hn)
  have hfu : f < u := by
    by_contra! hfu
    rw [hF, eval_mul, eval_C, sourceTriple_eval] at hFu
    have hs' := huv.trans (hvc.trans hcs)
    exact hFu.not_ge (mul_nonneg hα.le
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hfu) (sub_nonneg.mpr (hul.trans hlj).le))
        (sub_nonneg.mpr hs'.le)))
  obtain ⟨hR0, hR01, hRv⟩ := fourHeight_ratio_at_poles hu hul hlm hmv hvc hcd
  have hZ0 : 0 ≤ Z 0 := mul_nonneg (zero_lt_one.trans hR0).le (hH 0 le_rfl)
  have hZu : 0 ≤ Z u := mul_nonneg ((zero_lt_one.trans hR0).trans hR01).le (hH _ hu.le)
  have hZv : 0 ≤ Z v := mul_nonneg hRv.le (hH _ hv.le)
  have he {t : ℝ} (ht : t ∈ ({0, u, v} : Set ℝ)) :
      (α * B.eval t) * ((f - t) * (j - t) * (s - t)) =
        (l - t) * (m - t) * (c - t) * (d - t) * Z t := by
    have hh : t = 0 ∨ t = u ∨ t = v := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    have hne₀ : l ≠ t := by
      rcases hh with rfl | rfl | rfl
      · exact (hu.trans hul).ne'
      · exact hul.ne.symm
      · exact (hlm.trans hmv).ne
    have hne₁ : m ≠ t := by
      rcases hh with rfl | rfl | rfl
      · exact (hu.trans (hul.trans hlm)).ne'
      · exact (hul.trans hlm).ne.symm
      · exact hmv.ne
    calc
      _ = Q.eval t := by rw [hQeval t ht, hF, eval_mul, eval_C, sourceTriple_eval]; ring
      _ = _ := by
        rw [hQ]
        simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        let G := (t - l) * (t - m)
        let Dq := (t - c) * (t - d)
        have hG : G ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr hne₀.symm) (sub_ne_zero.mpr hne₁.symm)
        have hprod : (l - t) * (m - t) * (c - t) * (d - t) = G * Dq := by unfold G Dq; ring
        change Dq ^ 2 * H.eval t = (l - t) * (m - t) * (c - t) * (d - t) * (Dq / G * H.eval t)
        rw [hprod]
        field_simp [hG]
  have hsec := fourHeight_secant_pole_sum hB hu hul (hlm.trans hmv) (hvc.trans hcd) hBl hBd
  exact fourHeight_price_of_source_roots hf hfu hul hlj hjm hmv hvc hcs hsd hα hZ0 hZu hZv
    (by simpa only [sub_zero] using he (t := 0) (by simp))
    (he (t := u) (by simp)) (he (t := v) (by simp)) hsec

end SPR.N7
