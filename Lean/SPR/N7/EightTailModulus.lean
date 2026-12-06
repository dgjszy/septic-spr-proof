import SPR.N7.RootChart
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Modulus budget from two common reference zeros

Multiplying the ratios of the two spectra at the reference zeros
avoids selecting square-root signs. A larger product on the common
source side forces a lower bound on the modulus of the residual root.
-/

namespace SPR.N7

private theorem modulus_gt_of_squared_product {A H M M₀ ρ : ℝ}
    (hA : 0 < A) (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hρ : ρ ≤ 1)
    (hprice : A * M₀ < H) (heq : ρ * (A * M) ^ 2 = H ^ 2) : M₀ < M := by
  by_contra! hle
  have hsquare := pow_le_pow_left₀ (mul_nonneg hA.le hM)
    (mul_le_mul_of_nonneg_left hle hA.le) 2
  have hstrict := pow_lt_pow_left₀ hprice (mul_nonneg hA.le hM₀) (by decide : 2 ≠ 0)
  exact (lt_irrefl (H ^ 2)) (calc
    H ^ 2 = ρ * (A * M) ^ 2 := heq.symm
    _ ≤ 1 * (A * M) ^ 2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg _)
    _ ≤ (A * M₀) ^ 2 := by simpa only [one_mul] using hsquare
    _ < H ^ 2 := hstrict)

/-- The common-source comparison forces the modulus to exceed `TP / D`
once the exact squared ratio of the two spectra has been computed. -/
theorem eightTail_modulus_gt {k a f s B D P Q T A U C M β γ : ℝ}
    (ha : 0 < a) (hak : a < k) (hf : 0 < f) (hfQ : f < Q)
    (hs : 0 < s) (hsU : s < U) (hB : 0 < B) (hBA : B < A)
    (hD : 0 < D) (hP : 0 < P) (hT : 0 < T) (hC : 1 < C)
    (hM : 0 ≤ M) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hγ₁ : γ ≤ 1)
    (hprod : β * γ * (a * f * s * B * D * M) ^ 2 = (k * P * Q * T * A * U * C) ^ 2) :
    T * P / D < M := by
  have hk := ha.trans hak
  have hQ := hf.trans hfQ
  have hU := hs.trans hsU
  have hA := hB.trans hBA
  have hlarge : a * f * s * B < k * Q * U * A := by
    gcongr
  have hR : 0 < k * Q * U * A := by positivity
  have hC' : k * Q * U * A < k * Q * U * A * C := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hC hR
  apply modulus_gt_of_squared_product (A := a * f * s * B * D) (by positivity) hM
    (by positivity) (show β * γ ≤ 1 from
      (mul_le_mul_of_nonneg_left hγ₁ hβ).trans (by simpa only [mul_one] using hβ₁))
    _ hprod
  calc
    (a * f * s * B * D) * (T * P / D) = (a * f * s * B) * (T * P) := by
      field_simp [hD.ne'] <;> ring
    _ < (k * Q * U * A * C) * (T * P) :=
      mul_lt_mul_of_pos_right (hlarge.trans hC') (mul_pos hT hP)
    _ = k * P * Q * T * A * U * C := by ring

private theorem eightTail_spectral_product_aux {u v a b c f s p q τ A U C r₀ r₁ M : ℝ}
    (huv : u ≠ v) (hv : 0 < v) (ha : a ≠ v) (hf : f ≠ v) (hs : s ≠ v)
    (hp : p ≠ v) (hq : q ≠ v) (hτ : τ ≠ v) (hA : A ≠ v) (hU : U ≠ v) (hC : C ≠ v)
    (hr₀ : r₀ ≠ v)
    {L₀ L₁ F : ℝ → ℝ}
    (h₀ : ∀ t, L₀ t = (t - r₀) * (t - a) ^ 2 * (t - f) ^ 2 * (t - s) ^ 2)
    (ratio₁ : L₁ u / L₁ v = rootChart u v r₁ * (rootChart u v b) ^ 2 *
      (rootChart u v c) ^ 2 * M ^ 2)
    (hF : ∀ t, F t = t * (t - p) * (t - q) * (t - τ) * (t - A) * (t - U) * (t - C))
    (hu₀ : L₀ u = F u) (hu₁ : L₁ u = F u) (hv₀ : L₀ v = F v) (hv₁ : L₁ v = F v) :
    let χ := rootChart u v
    χ r₀ * χ r₁ * (χ a * χ f * χ s * (-χ b) * (-χ c) * M) ^ 2 =
      (χ 0 * (-χ p) * χ q * χ τ * (-χ A) * χ U * χ C) ^ 2 := by
  let χ := rootChart u v
  have factor (r : ℝ) (hr : r ≠ v) : (u - r) / (v - r) = χ r :=
    rootChart_at_zero_factor huv hr
  have hfirst : u / v = χ 0 := by simpa only [sub_zero] using factor 0 hv.ne
  have ratio₀ : L₀ u / L₀ v = χ r₀ * (χ a) ^ 2 * (χ f) ^ 2 * (χ s) ^ 2 := by
    rw [h₀ u, h₀ v]
    simp only [mul_div_mul_comm, ← div_pow, factor r₀ hr₀, factor a ha, factor f hf, factor s hs]
  have ratioF : F u / F v = χ 0 * χ p * χ q * χ τ * χ A * χ U * χ C := by
    rw [hF u, hF v]
    simp only [mul_div_mul_comm, hfirst, factor p hp, factor q hq, factor τ hτ,
      factor A hA, factor U hU, factor C hC]
  calc
    _ = (L₀ u / L₀ v) * (L₁ u / L₁ v) := by rw [ratio₀, ratio₁]; ring
    _ = (F u / F v) ^ 2 := by rw [hu₀, hu₁, hv₀, hv₁, pow_two]
    _ = _ := by rw [ratioF]; ring

private theorem eightTail_complex_ratio {u v b c r₁ : ℝ} {ζ : ℂ} {L₁ : ℝ → ℝ}
    (huv : u ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hr₁ : r₁ ≠ v) (hζ : ζ ≠ (v : ℂ))
    (h₁ : ∀ t, L₁ t = (t - r₁) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2) :
    L₁ u / L₁ v = rootChart u v r₁ * (rootChart u v b) ^ 2 * (rootChart u v c) ^ 2 *
      ‖rootChart (u : ℂ) (v : ℂ) ζ‖ ^ 2 := by
  rw [h₁ u, h₁ v]
  simp only [mul_div_mul_comm, ← div_pow, rootChart_at_zero_factor huv hr₁,
    rootChart_at_zero_factor huv hb, rootChart_at_zero_factor huv hc,
    rootChart_norm_at_zero_factor huv hζ]

/-- Two equalities of the actual spectra with the common source product,
one at each reference zero, yield the squared chart product identity. -/
theorem eightTail_spectral_product {u v a b c f s p q τ A U C r₀ r₁ : ℝ} {ζ : ℂ}
    (huv : u ≠ v) (hv : 0 < v) (hζ : ζ ≠ (v : ℂ))
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hf : f ≠ v) (hs : s ≠ v)
    (hp : p ≠ v) (hq : q ≠ v) (hτ : τ ≠ v) (hA : A ≠ v) (hU : U ≠ v) (hC : C ≠ v)
    (hr₀ : r₀ ≠ v) (hr₁ : r₁ ≠ v)
    {L₀ L₁ F : ℝ → ℝ}
    (h₀ : ∀ t, L₀ t = (t - r₀) * (t - a) ^ 2 * (t - f) ^ 2 * (t - s) ^ 2)
    (h₁ : ∀ t, L₁ t = (t - r₁) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2)
    (hF : ∀ t, F t = t * (t - p) * (t - q) * (t - τ) * (t - A) * (t - U) * (t - C))
    (hu₀ : L₀ u = F u) (hu₁ : L₁ u = F u) (hv₀ : L₀ v = F v) (hv₁ : L₁ v = F v) :
    let χ := rootChart u v
    let M := ‖rootChart (u : ℂ) (v : ℂ) ζ‖
    χ r₀ * χ r₁ * (χ a * χ f * χ s * (-χ b) * (-χ c) * M) ^ 2 =
      (χ 0 * (-χ p) * χ q * χ τ * (-χ A) * χ U * χ C) ^ 2 :=
  eightTail_spectral_product_aux huv hv ha hf hs hp hq hτ hA hU hC hr₀ h₀
    (eightTail_complex_ratio huv hb hc hr₁ hζ h₁) hF hu₀ hu₁ hv₀ hv₁

private theorem eightTail_spectral_bound_of_ratio {u v a b c f s p q τ A U C r₀ r₁ M : ℝ}
    (hr₀ : r₀ < 0) (hr₁ : r₁ < 0) (ha : 0 < a) (hau : a < u) (hub : u < b)
    (hbA : b < A) (hAc : A < c) (hcp : c < p) (hpv : p < v)
    (hvq : v < q) (hqf : q < f) (hfU : f < U) (hUs : U < s) (hsτ : s < τ) (hsC : s < C)
    (hM : 0 ≤ M) {L₀ L₁ F : ℝ → ℝ}
    (h₀ : ∀ t, L₀ t = (t - r₀) * (t - a) ^ 2 * (t - f) ^ 2 * (t - s) ^ 2)
    (h₁ : L₁ u / L₁ v = rootChart u v r₁ * (rootChart u v b) ^ 2 *
      (rootChart u v c) ^ 2 * M ^ 2)
    (hF : ∀ t, F t = t * (t - p) * (t - q) * (t - τ) * (t - A) * (t - U) * (t - C))
    (hu₀ : L₀ u = F u) (hu₁ : L₁ u = F u) (hv₀ : L₀ v = F v) (hv₁ : L₁ v = F v) :
    rootChart u v τ * (-rootChart u v p) / (-rootChart u v c) < M := by
  have hu := ha.trans hau
  have hcv := hcp.trans hpv
  have hAv := hAc.trans hcv
  have hbv := hbA.trans hAv
  have huv := hub.trans hbv
  have hv := hu.trans huv
  have hvf := hvq.trans hqf
  have hvU := hvf.trans hfU
  have hvs := hvU.trans hUs
  have hprice := eightTail_spectral_product_aux huv.ne hv (hau.trans huv).ne
    hvf.ne' hvs.ne' hpv.ne hvq.ne' (hvs.trans hsτ).ne' hAv.ne hvU.ne' (hvs.trans hsC).ne'
    (hr₀.trans hv).ne h₀ h₁ hF hu₀ hu₁ hv₀ hv₁
  apply eightTail_modulus_gt (rootChart_before_zero hau huv).1 (rootChart_lt_below huv ha (hau.trans huv))
    (zero_lt_one.trans (rootChart_tail huv hvq hqf).1) (rootChart_tail huv hvq hqf).2
    (zero_lt_one.trans (rootChart_tail huv hvU hUs).1) (rootChart_tail huv hvU hUs).2
    (neg_pos.mpr (rootChart_between hub hbv)) (neg_lt_neg (rootChart_lt_below huv hbA hAv))
    (neg_pos.mpr (rootChart_between (hub.trans (hbA.trans hAc)) hcv))
    (neg_pos.mpr (rootChart_between (hub.trans (hbA.trans (hAc.trans hcp))) hpv))
    (zero_lt_one.trans (rootChart_tail huv hvs hsτ).1) (rootChart_tail huv hvs hsC).1
    hM (rootChart_before_zero (hr₀.trans hu) huv).1.le
    (rootChart_before_zero (hr₀.trans hu) huv).2.le (rootChart_before_zero (hr₁.trans hu) huv).2.le
    hprice

/-- The original ordering of the five lower contacts and the common
source roots yields the modulus budget for the reflected price test. -/
theorem eightTail_spectral_modulus_gt {u v a b c f s p q τ A U C r₀ r₁ : ℝ} {ζ : ℂ}
    (hr₀ : r₀ < 0) (hr₁ : r₁ < 0) (ha : 0 < a) (hau : a < u) (hub : u < b)
    (hbA : b < A) (hAc : A < c) (hcp : c < p) (hpv : p < v)
    (hvq : v < q) (hqf : q < f) (hfU : f < U) (hUs : U < s) (hsτ : s < τ) (hsC : s < C)
    (hζ : ζ ≠ (v : ℂ)) {L₀ L₁ F : ℝ → ℝ}
    (h₀ : ∀ t, L₀ t = (t - r₀) * (t - a) ^ 2 * (t - f) ^ 2 * (t - s) ^ 2)
    (h₁ : ∀ t, L₁ t = (t - r₁) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2)
    (hF : ∀ t, F t = t * (t - p) * (t - q) * (t - τ) * (t - A) * (t - U) * (t - C))
    (hu₀ : L₀ u = F u) (hu₁ : L₁ u = F u) (hv₀ : L₀ v = F v) (hv₁ : L₁ v = F v) :
    rootChart u v τ * (-rootChart u v p) / (-rootChart u v c) <
      ‖rootChart (u : ℂ) (v : ℂ) ζ‖ := by
  have hcv := hcp.trans hpv
  have hbv := hbA.trans (hAc.trans hcv)
  have huv := hub.trans hbv
  have hv := ha.trans (hau.trans huv)
  exact eightTail_spectral_bound_of_ratio hr₀ hr₁ ha hau hub hbA hAc hcp hpv hvq hqf hfU hUs
    hsτ hsC (norm_nonneg _) h₀
    (eightTail_complex_ratio huv.ne hbv.ne hcv.ne (hr₁.trans hv).ne hζ h₁) hF hu₀ hu₁ hv₀ hv₁

/-- Two additional negative real factors cannot pay the modulus budget
forced by the actual source ratio at the two reference zeros. -/
theorem eightTail_spectral_negative_pair_impossible {u v a b c f s p q τ A U C r₀ r₁ r₂ r₃ : ℝ}
    (hr₀ : r₀ < 0) (hr₁ : r₁ < 0) (hr₂ : r₂ < 0) (hr₃ : r₃ < 0)
    (ha : 0 < a) (hau : a < u) (hub : u < b) (hbA : b < A) (hAc : A < c)
    (hcp : c < p) (hpv : p < v) (hvq : v < q) (hqf : q < f) (hfU : f < U)
    (hUs : U < s) (hsτ : s < τ) (hsC : s < C) {L₀ L₁ F : ℝ → ℝ}
    (h₀ : ∀ t, L₀ t = (t - r₀) * (t - a) ^ 2 * (t - f) ^ 2 * (t - s) ^ 2)
    (h₁ : ∀ t, L₁ t = (t - r₁) * (t - b) ^ 2 * (t - c) ^ 2 * (t - r₂) * (t - r₃))
    (hF : ∀ t, F t = t * (t - p) * (t - q) * (t - τ) * (t - A) * (t - U) * (t - C))
    (hu₀ : L₀ u = F u) (hu₁ : L₁ u = F u) (hv₀ : L₀ v = F v) (hv₁ : L₁ v = F v) : False := by
  have hu := ha.trans hau
  have hcv := hcp.trans hpv
  have hbv := hbA.trans (hAc.trans hcv)
  have huv := hub.trans hbv
  have hv := hu.trans huv
  have hvs := hvq.trans (hqf.trans (hfU.trans hUs))
  let χ := rootChart u v
  let M := Real.sqrt (χ r₂ * χ r₃)
  obtain ⟨h₂, h₂'⟩ := rootChart_before_zero (hr₂.trans hu) huv
  obtain ⟨h₃, h₃'⟩ := rootChart_before_zero (hr₃.trans hu) huv
  have hprod : 0 ≤ χ r₂ * χ r₃ := mul_nonneg h₂.le h₃.le
  have hM₂ : M ^ 2 = χ r₂ * χ r₃ := Real.sq_sqrt hprod
  have hM : M < 1 := by
    by_contra! hh
    have hsq := pow_le_pow_left₀ zero_le_one hh 2
    rw [hM₂, one_pow] at hsq
    have hlt : χ r₂ * χ r₃ < 1 := by
      simpa only [one_mul] using mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₂' h₃'.le h₂.le zero_lt_one
    exact hlt.not_ge hsq
  have factor (r : ℝ) (hr : r ≠ v) : (u - r) / (v - r) = χ r :=
    rootChart_at_zero_factor huv.ne hr
  have hratio : L₁ u / L₁ v = χ r₁ * (χ b) ^ 2 * (χ c) ^ 2 * M ^ 2 := by
    rw [h₁ u, h₁ v, hM₂]
    simp only [mul_div_mul_comm, ← div_pow, factor r₁ (hr₁.trans hv).ne,
      factor b hbv.ne, factor c hcv.ne, factor r₂ (hr₂.trans hv).ne, factor r₃ (hr₃.trans hv).ne,
      mul_assoc]
  have hbound := eightTail_spectral_bound_of_ratio hr₀ hr₁ ha hau hub hbA hAc hcp hpv hvq hqf hfU hUs
    hsτ hsC (Real.sqrt_nonneg _) h₀ hratio hF hu₀ hu₁ hv₀ hv₁
  have hD : 0 < -χ c := neg_pos.mpr (rootChart_between (hub.trans (hbA.trans hAc)) hcv)
  have hDP : -χ c < -χ p := neg_lt_neg (rootChart_lt_below huv hcp hpv)
  have hT := (rootChart_tail huv hvs hsτ).1
  have hfee : 1 < χ τ * (-χ p) / (-χ c) := by
    apply (lt_div_iff₀ hD).mpr
    calc
      1 * (-χ c) = -χ c := one_mul _
      _ < -χ p := hDP
      _ < χ τ * (-χ p) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hT (hD.trans hDP)
  exact (hfee.trans hbound).not_ge hM.le

end SPR.N7
