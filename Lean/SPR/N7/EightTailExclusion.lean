import SPR.N7.EightTailModulus
import SPR.N7.EightTailNormalization
import SPR.N7.EightTailResidualRoots
import SPR.N7.EightTailSaturation

/-!
# The eight-positive tail contradiction for the two lower spectra

The five lower contacts determine the double factors in the two lower
spectra. The common values at two reference zeros give the modulus
budget. This budget and the quadratic odd width exclude the upper
tail contact in the same box.
-/

namespace SPR.N7

open Polynomial SPR.General

private theorem source_spectrum_factors {P₀ : ℝ[X]} {p q τ A U C : ℝ}
    (hP : ∀ t : ℝ, P₀.eval t = (p - t) * (q - t) * (τ - t)) (t : ℝ) :
    t * P₀.eval t * ((A - t) * (U - t) * (C - t)) =
      t * (t - p) * (t - q) * (t - τ) * (t - A) * (t - U) * (t - C) := by
  rw [hP]
  ring

/-- Given the two lower spectrum factorizations with a conjugate-pair
residual and the original root order, the upper tail contact is impossible. -/
theorem eightTail_spectral_exclusion {K : Box 7} {P₀ S₀ S₁ : ℝ[X]}
    {u v a b c f s p q τ A U C r₀ r₁ z : ℝ} {ζ : ℂ}
    (hr₀ : r₀ < 0) (hr₁ : r₁ < 0) (ha : 0 < a) (hau : a < u) (hub : u < b)
    (hbA : b < A) (hAc : A < c) (hcp : c < p) (hpv : p < v)
    (hvq : v < q) (hqf : q < f) (hfU : f < U) (hUs : U < s) (hsτ : s < τ) (hsC : s < C)
    (hτz : τ < z) (hζ : ζ ≠ (v : ℂ))
    (hP : ∀ t : ℝ, P₀.eval t = (p - t) * (q - t) * (τ - t))
    (h₀ : ∀ t : ℝ, S₀.eval t = (t - r₀) * (t - a) ^ 2 * (t - f) ^ 2 * (t - s) ^ 2)
    (h₁ : ∀ t : ℝ, S₁.eval t = (t - r₁) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2)
    (hu₀ : S₀.eval u = u * P₀.eval u * ((A - u) * (U - u) * (C - u)))
    (hu₁ : S₁.eval u = u * P₀.eval u * ((A - u) * (U - u) * (C - u)))
    (hv₀ : S₀.eval v = v * P₀.eval v * ((A - v) * (U - v) * (C - v)))
    (hv₁ : S₁.eval v = v * P₀.eval v * ((A - v) * (U - v) * (C - v)))
    (hweak : ∀ t : ℝ, 0 < t → 0 ≤ S₁.eval t + t * P₀.eval t * (oddWidth K).eval t)
    (hcontact : S₁.eval z + z * P₀.eval z * (oddWidth K).eval z = 0) : False := by
  have hM := eightTail_spectral_modulus_gt hr₀ hr₁ ha hau hub hbA hAc hcp hpv hvq hqf hfU hUs
    hsτ hsC hζ h₀ h₁ (source_spectrum_factors (A := A) (U := U) (C := C) hP) hu₀ hu₁ hv₀ hv₁
  exact eightTail_no_tail_contact hr₁ (ha.trans hau) hub (hbA.trans hAc) hcp hpv hvq
    (hqf.trans (hfU.trans (hUs.trans hsτ))) hτz hζ hM.le hP h₁ hweak hcontact

/-- The five lower contacts of the two weak monic spectra and the common
root order rule out the same ordinary box's upper tail contact. The
factorization and both possible residual root types are accounted for. -/
theorem eightTail_exclusion_of_lower_contacts {K : Box 7} {P₀ S₀ S₁ : ℝ[X]}
    {u v a b c f s p q τ A U C z : ℝ}
    (ha : 0 < a) (hau : a < u) (hub : u < b) (hbA : b < A) (hAc : A < c)
    (hcp : c < p) (hpv : p < v) (hvq : v < q) (hqf : q < f) (hfU : f < U)
    (hUs : U < s) (hsτ : s < τ) (hsC : s < C) (hτz : τ < z)
    (hP : ∀ t : ℝ, P₀.eval t = (p - t) * (q - t) * (τ - t))
    (hm₀ : S₀.Monic) (hd₀ : S₀.natDegree = 7) (hzero₀ : 0 < S₀.eval 0)
    (hm₁ : S₁.Monic) (hd₁ : S₁.natDegree = 7) (hzero₁ : 0 < S₁.eval 0)
    (hn₀ : ∀ t : ℝ, 0 ≤ t → 0 ≤ S₀.eval t) (hn₁ : ∀ t : ℝ, 0 ≤ t → 0 ≤ S₁.eval t)
    (hSa : S₀.eval a = 0) (hSf : S₀.eval f = 0) (hSs : S₀.eval s = 0)
    (hSb : S₁.eval b = 0) (hSc : S₁.eval c = 0)
    (hu₀ : S₀.eval u = u * P₀.eval u * ((A - u) * (U - u) * (C - u)))
    (hu₁ : S₁.eval u = u * P₀.eval u * ((A - u) * (U - u) * (C - u)))
    (hv₀ : S₀.eval v = v * P₀.eval v * ((A - v) * (U - v) * (C - v)))
    (hv₁ : S₁.eval v = v * P₀.eval v * ((A - v) * (U - v) * (C - v)))
    (hweak : ∀ t : ℝ, 0 < t → 0 ≤ S₁.eval t + t * P₀.eval t * (oddWidth K).eval t)
    (hcontact : S₁.eval z + z * P₀.eval z * (oddWidth K).eval z = 0) : False := by
  have hb := ha.trans (hau.trans hub)
  have hbv := hbA.trans (hAc.trans (hcp.trans hpv))
  have hv := hb.trans hbv
  have haf := hau.trans (hub.trans (hbv.trans (hvq.trans hqf)))
  have hfs := hfU.trans hUs
  have hvU := hvq.trans (hqf.trans hfU)
  have hvs := hvU.trans hUs
  obtain ⟨r₀, hr₀, h₀⟩ := eightTail_three_contact_factor hm₀ hd₀ hzero₀ hn₀ ha haf hfs hSa hSf hSs
  obtain ⟨R, hRm, hRd, hRpos, hRnonneg, hR⟩ := eightTail_two_contact_residual
    hm₁ hd₁ hzero₁ hn₁ hb (hbA.trans hAc) hSb hSc
  have hEval (t : ℝ) : S₁.eval t = (t - b) ^ 2 * (t - c) ^ 2 * R.eval t := by
    simp only [hR, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_pow]
  obtain ⟨r₁, hr₁, hAlt⟩ := eightTail_residual_root_alternatives hRm hRd hRpos hRnonneg
  rcases hAlt with ⟨ζ, hζeval⟩ | ⟨r₂, r₃, hr₂₃, hr₃, hReal⟩
  · have h₁ (t : ℝ) : S₁.eval t = (t - r₁) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2 := by
      rw [hEval, hζeval]
      ring
    have hS₁v : 0 < S₁.eval v := by
      rw [hv₁]
      have hp : P₀.eval v < 0 := by
        rw [hP]
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (sub_neg.mpr hpv) (sub_pos.mpr hvq))
          (sub_pos.mpr (hvs.trans hsτ))
      have hH : (A - v) * (U - v) * (C - v) < 0 :=
        mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (sub_neg.mpr (hAc.trans (hcp.trans hpv))) (sub_pos.mpr hvU))
          (sub_pos.mpr (hvs.trans hsC))
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hv hp) hH
    have hζ : ζ ≠ (v : ℂ) := by
      intro he
      rw [h₁ v, he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hS₁v
      exact (lt_irrefl 0) hS₁v
    exact eightTail_spectral_exclusion hr₀ hr₁ ha hau hub hbA hAc hcp hpv hvq hqf hfU hUs
      hsτ hsC hτz hζ hP h₀ h₁ hu₀ hu₁ hv₀ hv₁ hweak hcontact
  · have h₁ (t : ℝ) : S₁.eval t = (t - r₁) * (t - b) ^ 2 * (t - c) ^ 2 * (t - r₂) * (t - r₃) := by
      rw [hEval, hReal]
      ring
    exact eightTail_spectral_negative_pair_impossible hr₀ hr₁ (hr₂₃.trans hr₃) hr₃ ha hau hub hbA
      hAc hcp hpv hvq hqf hfU hUs hsτ hsC h₀ h₁
      (source_spectrum_factors (A := A) (U := U) (C := C) hP) hu₀ hu₁ hv₀ hv₁

end SPR.N7
