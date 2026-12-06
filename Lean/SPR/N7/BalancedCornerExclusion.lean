import SPR.N7.BalancedResidual
import SPR.N7.BalancedTailContacts

/-!
# The balanced corner contradiction

The two early corner pairs force the residual to increase. The two late
contacts force a decrease between the second upper source odd root and
the second reference odd root. Both comparisons use one residual and the
same four corners.
-/

namespace SPR.N7

open Polynomial

/-- Actual corner spectra with the balanced early and late layout have
incompatible residual values. The original and reflected layouts can
use different positive leading coefficients. -/
theorem balanced_exclusion_of_corner_spectra_and_late_contacts {V L Q D : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v f₁ f₂ z i e k f j h κ B₀ S₀ : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂)
    (hui : u < i) (hiv : i < v) (hre : r₂ < e) (hek : e < k) (hkf : k < f) (hfc : f < c₂)
    (hcj : c₂ < j) (hjr₃ : j < r₃) (hr₃c : r₃ < c₃) (hr₃h : r₃ < h)
    (hcz : c₂ < z) (hzc : z < c₃) (hκ : 0 < κ) (hB₀ : 0 < B₀) (hS₀ : 0 < S₀)
    (hQlead : 0 < Q.leadingCoeff) (hQdeg : Q.natDegree = 7) (hQ₀ : 0 < Q.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hVdeg : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i) (hVa : 0 < V.eval a)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C κ * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p)
    (hQk : Q.eval k = (C κ * sourceTriple r₁ r₂ r₃).eval k * (sourceTriple f₁ f₂ z).eval k)
    (hDdeg : D.natDegree ≤ 3) (hD₀ : 0 < D.eval 0) (hDk : 0 < D.eval k) (hDj : 0 < D.eval j)
    (hzero : ∀ t ∈ ({e, f} : Set ℝ),
      B₀ * ((t - r₁) * (t - r₂) * (r₃ - t)) * D.eval t -
        t * (t - c₁) * (c₂ - t) * (c₃ - t) *
          (S₀ * ((t - i) * (t - k) * (h - t))) = 0) : False := by
  have huv := hui.trans hiv
  have hc₁r₂ := hcu.trans (huv.trans hvr₂)
  have hr₁c₁ := hra.trans (haf₁.trans (hf₁b.trans hbc))
  have hr₁i := hr₁c₁.trans (hcu.trans hui)
  have hr₂₀ := hr₁.trans (hr₁c₁.trans hc₁r₂)
  have hr₂c₂ := hre.trans (hek.trans (hkf.trans hfc))
  have hc₂r₃ := hcj.trans hjr₃
  have hvk := hvr₂.trans (hre.trans hek)
  have hkc := hkf.trans hfc
  obtain ⟨H, hHm, hHdeg, hQf, hHinc⟩ := balanced_residual_of_corner_spectra hr₁ hra haf₁ hf₁b hbc
    hcu huf₂ hf₂v hvr₂ hr₂c₂ hcz hzc hc₂r₃ hr₃c hκ hQlead hQdeg hQ₀ hQu hQv hLa hLb
    hnQ hnL hdiff hVdeg hV hVa hBQ
  have hrise := balanced_tail_shape_rises_of_late_contacts hr₁c₁ hr₁i hc₁r₂ (hiv.trans hvr₂) hr₂₀
    hre hek hkf hfc hcj hjr₃ hr₃c hr₃h hB₀ hS₀ hDdeg hD₀ hDk hDj hzero
  have hspec (t : ℝ) (ht : t ∈ ({k, c₂} : Set ℝ)) :
      Q.leadingCoeff * ((t - u)^2 * (t - v)^2 * H.eval t) =
        κ * ((t - r₁) * (t - r₂) * (r₃ - t)) * ((t - f₁) * (t - f₂) * (z - t)) := by
    have ht' : t = k ∨ t = c₂ := by simpa using ht
    have htQ : Q.eval t = (C κ * sourceTriple r₁ r₂ r₃).eval t * (sourceTriple f₁ f₂ z).eval t := by
      rcases ht' with rfl | rfl
      · exact hQk
      · exact hBQ 2
    rw [← hQf t, htQ, eval_mul, eval_C, sourceTriple_eval, sourceTriple_eval]
    ring
  have hdrop := balancedTailShape_forces_residual_drop (hr₁c₁.trans hc₁r₂) (hre.trans hek) hkc hc₂r₃
    (hc₂r₃.trans hr₃c) hcu (hf₁b.trans (hbc.trans hcu)) hiv hf₂v huv hvk hcz hQlead hκ hspec hrise
  have hak := haf₁.trans (hf₁b.trans (hbc.trans (hcu.trans (huv.trans hvk))))
  exact hdrop.not_gt (hHinc hak.le (hak.trans hkc).le hkc)

end SPR.N7
