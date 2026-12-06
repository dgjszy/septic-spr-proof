import Mathlib.Data.Real.Sqrt
import SPR.N7.EndpointCertificate.ZeroEnd

/-!
# Terminal ratio comparison for the zero-end layout

After the real contact geometry supplies the products in equations
(16) and (19), the two signs from (20) pay for the ratio comparison.
The square-root estimate here uses the same three parameters as the
polynomial certificate.
-/

namespace SPR.N7.EndpointCertificate

/-- The exact excess in the two-root comparison is the factor
`(1 + ℓ) * k ^ 2` times the polynomial `E` in (20). -/
theorem zeroEnd_numerator_identity (c k ℓ : ℝ) :
    let h := 1 - c
    let t := k ^ 2
    let q := (1 + (c + ℓ) * t) ^ 2 + 4 * h * t
    let dh := 1 + h * t
    let dc := 1 + c * ℓ * t
    let b₀ := h + c ^ 2 * t
    let x := (1 + ℓ) * t
    let E := 1 + (ℓ - 2) * t - (c * ℓ + c ^ 2) * t ^ 2
    q * (1 - c * t) = dh * (dh * dc + b₀ * x) + x * E := by
  dsimp
  ring

/-- Algebraic step from the two terminal signs to the zero-end ratio bound.
Here `δ` is the positive denominator factor and `d` its constant plus
quadratic contribution after multiplying by `(1 + b)^2`. -/
theorem zeroEnd_ratio_bound {k b δ d E N C₀ C₁ B₁ B₂ : ℝ}
    (hk : 0 < k) (hb : 0 ≤ b) (hδ : 0 < δ) (hC₀ : 0 < C₀) (hB₂ : 0 < B₂)
    (hlower : k * B₁ ≤ b * B₂)
    (hprod : δ * (1 + b) ^ 2 = d + 2 * b * δ)
    (hnum : N = d + k ^ 2 * E)
    (hA : 0 < C₀ - k ^ 2 * C₁)
    (hP : 0 < 2 * B₁ * δ * (C₀ - k ^ 2 * C₁) - k * B₂ * (E * C₀ + d * C₁)) :
    k ^ 2 * C₁ / C₀ < 1 - N / (δ * (1 + b) ^ 2) := by
  let A := C₀ - k ^ 2 * C₁
  have hApos : 0 < A := hA
  have hscale : 0 ≤ 2 * δ * A := by positivity
  have hlow := mul_le_mul_of_nonneg_left hlower hscale
  have hpay : B₂ * (k ^ 2 * (E * C₀ + d * C₁)) < B₂ * (2 * b * δ * A) := by
    calc
      _ < 2 * δ * A * (k * B₁) := by
        have hstrict := mul_pos hk hP
        dsimp [A]
        linear_combination hstrict
      _ ≤ B₂ * (2 * b * δ * A) := by linear_combination hlow
  have hpaid := lt_of_mul_lt_mul_left hpay hB₂.le
  have hden : 0 < δ * (1 + b) ^ 2 := by positivity
  rw [one_sub_div hden.ne']
  apply (div_lt_div_iff₀ hC₀ hden).2
  rw [hprod, hnum]
  dsimp [A] at hpaid
  linear_combination hpaid

private theorem sqrt_h_chord {h : ℝ} (hh : 1 / 4 ≤ h) (hh' : h ≤ 1) :
    (1 + 2 * h) / 3 ≤ √h := by
  have hnon : 0 ≤ h := by linarith
  have hl : 1 / 2 ≤ √h := (Real.le_sqrt (by norm_num) hnon).2 (by norm_num; linarith)
  have hr : √h ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by simpa using hh')
  have hfactor := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2 * √h - 1 by linarith)
  nlinarith only [hfactor, Real.sq_sqrt hnon]

private theorem sqrt_increment {h x : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x) (hupper : h + x ≤ 1) :
    √h + x / 2 ≤ √(h + x) := by
  have hsum : 0 ≤ h + x := add_nonneg hh hx
  have hle : √h ≤ √(h + x) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hx)
  have h₁ : √(h + x) ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by simpa using hupper)
  have h₂ : √h ≤ 1 := hle.trans h₁
  have hmul := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 2 - (√(h + x) + √h) by linarith)
  nlinarith only [hmul, Real.sq_sqrt hh, Real.sq_sqrt hsum]

private theorem sqrt_one_add_chord {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 5 / 7) :
    1 + 3 * ℓ / 7 ≤ √(1 + ℓ) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  have hprod := mul_le_mul_of_nonneg_left hℓ' hℓ
  nlinarith only [hprod, hℓ]

/-- The radical in the zero-end two-root comparison is at least the
rational bound used in the certificate. Its denominator is bounded
above by the arithmetic mean of its two positive factors. -/
theorem zeroEnd_radical_lower {h x ℓ k U V : ℝ}
    (hh : 1 / 4 ≤ h) (hx : 0 ≤ x) (hhx : h + x ≤ 1)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 5 / 7) (hk : 0 ≤ k) (hU : 0 < U) (hV : 0 < V) :
    k * (2 + 4 * h + 3 * x) * (7 + 3 * ℓ) ≤
      √((h + x) * ((1 + ℓ) * k ^ 2) / (U * V)) * (21 * (U + V)) := by
  have hnon : 0 ≤ h := by linarith
  have hsum : 0 ≤ h + x := add_nonneg hnon hx
  have hℓsum : 0 ≤ 1 + ℓ := by positivity
  have hchord := sqrt_h_chord hh (by linarith)
  have hinc := sqrt_increment hnon hx hhx
  have ha : (2 + 4 * h + 3 * x) / 6 ≤ √(h + x) := by linarith
  have hc : (7 + 3 * ℓ) / 7 ≤ √(1 + ℓ) := by
    linarith only [sqrt_one_add_chord hℓ hℓ']
  have hm := mul_le_mul ha hc (by positivity) (Real.sqrt_nonneg _)
  have hbound : k * (2 + 4 * h + 3 * x) * (7 + 3 * ℓ) ≤
      42 * (√(h + x) * (√(1 + ℓ) * k)) := by
    have hscale := mul_le_mul_of_nonneg_left hm hk
    linear_combination 42 * hscale
  have hmean : √(U * V) ≤ (U + V) / 2 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [sq_nonneg (U - V)]
  have hroot : 0 < √(U * V) := Real.sqrt_pos.2 (mul_pos hU hV)
  rw [Real.sqrt_div (mul_nonneg hsum (mul_nonneg hℓsum (sq_nonneg k))), Real.sqrt_mul hsum,
    Real.sqrt_mul hℓsum, Real.sqrt_sq hk]
  apply hbound.trans
  have hratio : 42 ≤ 21 * (U + V) / √(U * V) := by
    apply (le_div_iff₀ hroot).2
    linarith
  calc
    _ ≤ (√(h + x) * (√(1 + ℓ) * k)) * (21 * (U + V) / √(U * V)) := by
      rw [mul_comm 42]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

/-- The rational lower bound for the actual radical on the closed
zero-end parameter region. -/
theorem zeroEnd_radical_lower_on_region {c k ℓ : ℝ} (hk : k ∈ Set.Icc 0 (5 / 6))
    (hc : c ∈ Set.Icc (k / 2) (3 / 4)) (hℓ : ℓ ∈ Set.Icc 0 (5 / 7)) :
    let h := 1 - c
    let t := k ^ 2
    let b := √((h + c ^ 2 * t) * ((1 + ℓ) * t) / ((1 + h * t) * (1 + c * ℓ * t)))
    k * (2 + 4 * h + 3 * c ^ 2 * t) * (7 + 3 * ℓ) ≤
      b * (21 * (2 + (h + c * ℓ) * t)) := by
  have hk₀ : 0 ≤ k := hk.1
  have hc₀ : 0 ≤ c := by linarith [hc.1]
  have hh : 1 / 4 ≤ 1 - c := by linarith [hc.2]
  have hh₀ : 0 ≤ 1 - c := by linarith
  have hkt : k ^ 2 ≤ 1 := pow_le_one₀ hk₀ (by linarith [hk.2])
  have hct : c * k ^ 2 ≤ 1 := by
    calc
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hkt hc₀
      _ ≤ 1 := by linarith [hc.2]
  have hsum : 1 - c + c ^ 2 * k ^ 2 ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hct hc₀]
  have hℓ₀ : 0 ≤ ℓ := hℓ.1
  have hU : 0 < 1 + (1 - c) * k ^ 2 := by positivity
  have hV : 0 < 1 + c * ℓ * k ^ 2 := by positivity
  dsimp
  rw [show 2 + (1 - c + c * ℓ) * k ^ 2 =
      (1 + (1 - c) * k ^ 2) + (1 + c * ℓ * k ^ 2) by ring]
  simpa only [mul_assoc] using zeroEnd_radical_lower hh (by positivity) hsum hℓ₀ hℓ.2 hk₀ hU hV

/-- The normalized late-root estimates place the parameters in the
closed domain of the zero-end polynomial certificate. -/
theorem zeroEnd_region_of_late_bounds {c k ℓ : ℝ} (hc : c ∈ Set.Icc (1 / 4) (3 / 4))
    (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) (hℓsq : ℓ ^ 2 ≤ 1 / 2)
    (hbelowR : (3 * (1 - c)) * k ^ 2 ≤ 1)
    (hbelowV : (1 + c) * k ^ 2 ≤ 1)
    (hwidth : (2 * (1 - c) ^ 2) * k ^ 2 ≤ c) :
    k ∈ Set.Icc 0 (5 / 6) ∧ c ∈ Set.Icc (k / 2) (3 / 4) ∧ ℓ ∈ Set.Icc 0 (5 / 7) := by
  have hc₀ : 0 ≤ c := by linarith [hc.1]
  have ht : k ^ 2 ≤ 2 / 3 := by
    by_cases h : c ≤ 1 / 2
    · have hf : (3 : ℝ) / 2 ≤ 3 * (1 - c) := by linarith
      linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg k), hbelowR]
    · have hf : (3 : ℝ) / 2 ≤ 1 + c := by linarith
      linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg k), hbelowV]
  have hku : k ≤ 5 / 6 := by
    by_contra! hn
    have hprod := mul_pos (sub_pos.mpr hn) (show 0 < k + 5 / 6 by positivity)
    nlinarith only [ht, hprod]
  have hℓu : ℓ ≤ 5 / 7 := by
    by_contra! hn
    have hprod := mul_pos (sub_pos.mpr hn) (show 0 < ℓ + 5 / 7 by positivity)
    nlinarith only [hℓsq, hprod]
  refine ⟨⟨hk, hku⟩, ⟨?_, hc.2⟩, ⟨hℓ, hℓu⟩⟩
  by_cases h : c ≤ 1 / 2
  · have hchord : 4 * c ^ 2 ≤ 2 * c := by
      nlinarith only [mul_nonneg hc₀ (sub_nonneg.mpr h)]
    have hq : 0 ≤ -(4 * c ^ 2 - 6 * c + 1) := by linarith only [hc.1, hchord]
    have hprod := mul_nonneg (show 0 ≤ 1 - 2 * c by linarith) hq
    have hgate : 0 ≤ 8 * c * (1 - c) ^ 2 - 1 := by linear_combination hprod
    have hcompare : c ≤ (2 * (1 - c) ^ 2) * (2 * c) ^ 2 := by
      linear_combination mul_nonneg hc₀ hgate
    have hcoef : 0 < 2 * (1 - c) ^ 2 := by
      have hh : 0 < 1 - c := by linarith
      positivity
    have hsq := (mul_le_mul_iff_of_pos_left hcoef).mp (hwidth.trans hcompare)
    by_contra! hn
    have hp := mul_pos (show 0 < k - 2 * c by linarith) (show 0 < k + 2 * c by linarith [hc.1])
    nlinarith only [hsq, hp]
  · linarith

end SPR.N7.EndpointCertificate
