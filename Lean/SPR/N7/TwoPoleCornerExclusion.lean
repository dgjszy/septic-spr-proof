import SPR.N7.BalancedTailContacts
import SPR.N7.TwoPoleResidual

/-!
# The one-end two-pole contradiction

The early contacts bound the second Hermite difference of the original
odd width. The two late contacts force the residual of the same upper
corner spectrum to drop, contradicting its monotonicity.
-/

namespace SPR.N7

open Polynomial

/-- The normalized one-end corner spectra and contact order of E05 are
incompatible. The upper spectrum can have any degree at most six. -/
theorem twoPole_exclusion_of_corner_spectra_and_late_contacts {V L Q D : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ a b u v f₁ f₂ z i e k f j h κ B₀ S₀ : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂)
    (hui : u < i) (hiv : i < v) (hre : r₂ < e) (hek : e < k) (hkf : k < f) (hfc : f < c₂)
    (hcj : c₂ < j) (hjr₃ : j < r₃) (hr₃h : r₃ < h) (hcz : c₂ < z)
    (hκ : 0 < κ) (hB₀ : 0 < B₀) (hS₀ : 0 < S₀)
    (hQdeg : Q.natDegree ≤ 6) (hQlead : Q.coeff 6 = κ - S₀) (hQ₀ : 0 < Q.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (twoPoleReference c₁ c₂).eval t * V.eval t)
    (hVdeg : V.natDegree ≤ 3) (hV : ∀ n, 0 ≤ V.coeff n) (hVa : 0 < V.eval a)
    (hBQ : ∀ i : Fin 3, let p := (![0, c₁, c₂] : Fin 3 → ℝ) i
      Q.eval p = (C κ * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p)
    (hQk : Q.eval k = (C κ * sourceTriple r₁ r₂ r₃).eval k * (sourceTriple f₁ f₂ z).eval k)
    (hDdeg : D.natDegree ≤ 3) (hD₀ : 0 < D.eval 0) (hDk : 0 < D.eval k) (hDj : 0 < D.eval j)
    (hzero : ∀ t ∈ ({e, f} : Set ℝ),
      B₀ * ((t - r₁) * (t - r₂) * (r₃ - t)) * D.eval t -
        t * (t - c₁) * (c₂ - t) * (S₀ * ((t - i) * (t - k) * (h - t))) = 0) : False := by
  have ha := hr₁.trans hra
  have hab := haf₁.trans hf₁b
  have hb := ha.trans hab
  have hbu := hbc.trans hcu
  have huv := hui.trans hiv
  have hvk := hvr₂.trans (hre.trans hek)
  have hkc := hkf.trans hfc
  have hc₁r₂ := hcu.trans (huv.trans hvr₂)
  have hr₁c₁ := hra.trans (hab.trans hbc)
  have hr₁i := hr₁c₁.trans (hcu.trans hui)
  have hr₂₀ := hr₁.trans (hr₁c₁.trans hc₁r₂)
  have hr₂c₂ := hre.trans (hek.trans hkc)
  have hvc₂ := hvr₂.trans hr₂c₂
  have hc₂r₃ := hcj.trans hjr₃
  have hz : 0 < z := hb.trans (hbu.trans (huv.trans (hvc₂.trans hcz)))
  have hQb : Q.eval b = (twoPoleReference c₁ c₂).eval b * V.eval b := by
    rw [hdiff b hb.le, hLb, zero_add]
  have hprice := twoPole_price_of_corner_roots hr₁ (hra.trans hab) (ha.trans haf₁) hf₁b
    hbc hcu huf₂ hf₂v hvr₂ hr₂c₂ hcz hc₂r₃ hκ hQdeg hQlead hQu hQv hQb hBQ
  have hAz : 0 < (twoPoleReference c₁ c₂).eval z := by
    rw [twoPoleReference_eval]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hz (sub_neg.mpr (hcu.trans
      (huv.trans (hvc₂.trans hcz))))) (sub_neg.mpr hcz)
  have hbound := twoPole_width_hermite_lt_early_price ha.le hab hbu huv (hvc₂.trans hcz)
    hS₀ hVdeg hV hAz (hnL z hz.le) (hdiff z hz.le) hprice
  obtain ⟨H, _, hdegree, _, hnH, hfact⟩ :=
    weak_spectrum_two_contact_residual hQ₀ hnQ (hb.trans hbu) huv hQu hQv
  have hQf (t : ℝ) : Q.eval t = (t - u) ^ 2 * (t - v) ^ 2 * H.eval t := by
    rw [hfact]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_pow]
  have hQa : 0 < Q.eval a := by
    rw [hdiff a ha.le, hLa, zero_add, twoPoleReference_eval]
    exact mul_pos (mul_pos (mul_pos ha (sub_pos.mpr (hab.trans hbc)))
      (sub_pos.mpr (hab.trans (hbu.trans (huv.trans hvc₂))))) hVa
  have hHa : 0 < H.eval a := by
    rw [hQf] at hQa
    exact pos_of_mul_pos_right hQa (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmono := twoPole_residual_monoOn ha hab hbc hcu huv hvc₂ (by omega) hnH hHa
    hQf hdiff hnL hLa hLb (cubicWidth_derivative_nonneg hVdeg hV ha.le) hbound
  have hrise := twoPole_tail_shape_rises_of_late_contacts hr₁c₁ hr₁i hc₁r₂ (hiv.trans hvr₂)
    hr₂₀ hre hek hkf hfc hcj hjr₃ hr₃h hB₀ hS₀ hDdeg hD₀ hDk hDj hzero
  have hspec (t : ℝ) (ht : t ∈ ({k, c₂} : Set ℝ)) :
      (t - u) ^ 2 * (t - v) ^ 2 * H.eval t =
        κ * ((t - r₁) * (t - r₂) * (r₃ - t)) * ((t - f₁) * (t - f₂) * (z - t)) := by
    have ht' : t = k ∨ t = c₂ := by simpa using ht
    have htQ : Q.eval t = (C κ * sourceTriple r₁ r₂ r₃).eval t * (sourceTriple f₁ f₂ z).eval t := by
      rcases ht' with rfl | rfl
      · exact hQk
      · exact hBQ 2
    rw [← hQf t, htQ, eval_mul, eval_C, sourceTriple_eval, sourceTriple_eval]
    ring
  have hdrop := twoPoleTailShape_forces_residual_drop (hr₁c₁.trans hc₁r₂) (hre.trans hek)
    hkc hc₂r₃ hcu (hf₁b.trans hbu) hiv hf₂v huv hvk hcz hκ hspec hrise
  have hak := hab.trans (hbu.trans (huv.trans hvk))
  exact hdrop.not_ge (hmono hak.le (hak.trans hkc).le hkc.le)

end SPR.N7
