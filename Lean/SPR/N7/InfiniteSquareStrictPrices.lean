import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Exact strict-price signs on the infinite exterior chart

The normalized quadratic fixes the two early contact values.
The affine physical amplitude and its strict square-root
price give four positive factors and two polynomial signs.
-/

namespace SPR.N7

/-- The exact scalar quantities of the infinite exterior sign chart. -/
noncomputable def infiniteSquarePrices (t g a B : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((1 - t) * a + B - t, (t - g) * B - g * a,
    (1 - t) * B - g * (1 - B), (t - g) - (1 - t + g) * a)

/-- The actual amplitude equality gives the same common positive
denominator for all three physical contact-price numerators. -/
theorem infiniteSquare_price_identities {t g a B e : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (ha : 0 < a) (hB : t < B) (he : 0 < e)
    (hK₀ : 0 < 1 + g / e) (hKt : 0 < 1 - (1 - t) * (t - g) / e)
    (hE : t = (1 - t) * a * (1 + g / e) + B * (1 - (1 - t) * (t - g) / e)) :
    let N := (infiniteSquarePrices t g a B).1
    let W := (infiniteSquarePrices t g a B).2.1
    let W₀ := (infiniteSquarePrices t g a B).2.2.1
    let Wt := (infiniteSquarePrices t g a B).2.2.2
    0 < N ∧ 0 < W ∧ 0 < W₀ ∧ 0 < Wt ∧
      e * N = (1 - t) * W ∧ (e + g) * N = t * W₀ ∧
      (e - (1 - t) * (t - g)) * N = t * (1 - t) * Wt := by
  let N := (infiniteSquarePrices t g a B).1
  let W := (infiniteSquarePrices t g a B).2.1
  let W₀ := (infiniteSquarePrices t g a B).2.2.1
  let Wt := (infiniteSquarePrices t g a B).2.2.2
  have hlambda := sub_pos.mpr ht₁
  have hN : 0 < N := by
    change 0 < (1 - t) * a + B - t
    linarith only [mul_pos hlambda ha, hB]
  have hE' := hE
  field_simp [he.ne'] at hE'
  have h0 : e * N = (1 - t) * W := by
    unfold N W infiniteSquarePrices
    dsimp only
    linear_combination -hE'
  have h1 : (e + g) * N = t * W₀ := by
    dsimp only [N, W₀, infiniteSquarePrices] at h0 ⊢
    dsimp only [W, infiniteSquarePrices] at h0
    linear_combination h0
  have h2 : (e - (1 - t) * (t - g)) * N = t * (1 - t) * Wt := by
    dsimp only [N, Wt, infiniteSquarePrices] at h0 ⊢
    dsimp only [W, infiniteSquarePrices] at h0
    linear_combination h0
  have hW : 0 < W := by
    have h := mul_pos he hN
    rw [h0] at h
    exact pos_of_mul_pos_right h hlambda.le
  have hW₀ : 0 < W₀ := by
    have h : 0 < e + g := by
      have ht' := mul_pos he hK₀
      rwa [mul_add, mul_one, mul_div_cancel₀ _ he.ne'] at ht'
    have hh := mul_pos h hN
    rw [h1] at hh
    exact pos_of_mul_pos_right hh ht.le
  have hWt : 0 < Wt := by
    have h : 0 < e - (1 - t) * (t - g) := by
      have ht' := mul_pos he hKt
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ he.ne'] at ht'
    have hh := mul_pos h hN
    rw [h2] at hh
    exact pos_of_mul_pos_right hh (mul_nonneg ht.le hlambda.le)
  exact ⟨hN, hW, hW₀, hWt, h0, h1, h2⟩

/-- The same strict baseline gives the two positive discriminant
signs in the rational infinite exterior chart. -/
theorem infiniteSquare_price_discriminants {t g a B e : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (ha : 0 < a) (hB : t < B) (he : 0 < e)
    (hK₀ : 0 < 1 + g / e) (hKt : 0 < 1 - (1 - t) * (t - g) / e)
    (hE : t = (1 - t) * a * (1 + g / e) + B * (1 - (1 - t) * (t - g) / e))
    (hprice : (1 - t) * a * Real.sqrt (1 + g / e) +
      B * Real.sqrt (1 - (1 - t) * (t - g) / e) < t) :
    let W := (infiniteSquarePrices t g a B).2.1
    let W₀ := (infiniteSquarePrices t g a B).2.2.1
    let Wt := (infiniteSquarePrices t g a B).2.2.2
    let L := t * W - (1 - t) * a ^ 2 * W₀ - B ^ 2 * Wt
    0 < L ∧ 0 < L ^ 2 - 4 * (1 - t) * a ^ 2 * B ^ 2 * W₀ * Wt := by
  let K₀ := 1 + g / e
  let Kt := 1 - (1 - t) * (t - g) / e
  let N := (infiniteSquarePrices t g a B).1
  let W := (infiniteSquarePrices t g a B).2.1
  let W₀ := (infiniteSquarePrices t g a B).2.2.1
  let Wt := (infiniteSquarePrices t g a B).2.2.2
  let L := t * W - (1 - t) * a ^ 2 * W₀ - B ^ 2 * Wt
  have hlambda := sub_pos.mpr ht₁
  have hB₀ := ht.trans hB
  obtain ⟨hN, hW, hW₀, hWt, h0, h1, h2⟩ :=
    infiniteSquare_price_identities ht ht₁ ha hB he hK₀ hKt hE
  have hN' : 0 < N := hN
  have hW' : 0 < W := hW
  have hF (z : ℝ) (hz : 0 ≤ z) : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
  have hS : 0 < Real.sqrt (t * W) := Real.sqrt_pos.mpr (mul_pos ht hW)
  have hK₀mult : K₀ * e = e + g := by unfold K₀; field_simp [he.ne']
  have hKtmult : Kt * e = e - (1 - t) * (t - g) := by unfold Kt; field_simp [he.ne']
  have hK₀' : (1 - t) * (t * W) * K₀ = t ^ 2 * W₀ := by
    change e * N = (1 - t) * W at h0
    change (e + g) * N = t * W₀ at h1
    linear_combination -(t * K₀) * h0 + t * N * hK₀mult + t * h1
  have hKt' : (t * W) * Kt = t ^ 2 * Wt := by
    apply mul_left_cancel₀ hlambda.ne'
    change e * N = (1 - t) * W at h0
    change (e - (1 - t) * (t - g)) * N = t * (1 - t) * Wt at h2
    linear_combination -(t * Kt) * h0 + t * N * hKtmult + t * h2
  have hroot₀ :
      (1 - t) * Real.sqrt (t * W) * Real.sqrt K₀ = t * Real.sqrt ((1 - t) * W₀) := by
    apply (sq_eq_sq₀
      (mul_nonneg (mul_nonneg hlambda.le hS.le) (Real.sqrt_nonneg _))
      (mul_nonneg ht.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos ht hW').le,
      Real.sq_sqrt (show 0 ≤ K₀ from hK₀.le),
      Real.sq_sqrt (show 0 ≤ (1 - t) * W₀ from (mul_pos hlambda hW₀).le)]
    linear_combination (1 - t) * hK₀' 
  have hroot₁ : Real.sqrt (t * W) * Real.sqrt Kt = t * Real.sqrt Wt := by
    rw [← Real.sqrt_mul (mul_pos ht hW').le, hKt', Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le]
  have hsqrt :
      a * Real.sqrt ((1 - t) * W₀) + B * Real.sqrt Wt < Real.sqrt (t * W) := by
    apply lt_of_mul_lt_mul_left _ ht.le
    have hh := mul_lt_mul_of_pos_left hprice hS
    change Real.sqrt (t * W) * ((1 - t) * a * Real.sqrt K₀ + B * Real.sqrt Kt) <
      Real.sqrt (t * W) * t at hh
    calc
      t * (a * Real.sqrt ((1 - t) * W₀) + B * Real.sqrt Wt) =
          a * (t * Real.sqrt ((1 - t) * W₀)) + B * (t * Real.sqrt Wt) := by ring
      _ = Real.sqrt (t * W) * ((1 - t) * a * Real.sqrt K₀ + B * Real.sqrt Kt) := by
        rw [← hroot₀, ← hroot₁]
        ring
      _ < Real.sqrt (t * W) * t := hh
      _ = _ := by ring
  let p := a * Real.sqrt ((1 - t) * W₀)
  let q := B * Real.sqrt Wt
  have hp : 0 < p := mul_pos ha (Real.sqrt_pos.mpr (mul_pos hlambda hW₀))
  have hq : 0 < q := mul_pos hB₀ (Real.sqrt_pos.mpr hWt)
  have hs := (sq_lt_sq₀ (add_nonneg hp.le hq.le) hS.le).mpr hsqrt
  rw [Real.sq_sqrt (mul_pos ht hW').le] at hs
  have hp₂ : p ^ 2 = (1 - t) * a ^ 2 * W₀ := by
    unfold p
    rw [mul_pow, Real.sq_sqrt (mul_pos hlambda hW₀).le]
    ring
  have hq₂ : q ^ 2 = B ^ 2 * Wt := by
    unfold q
    rw [mul_pow, Real.sq_sqrt hWt.le]
  have hbound : 2 * p * q < L := by
    unfold L
    rw [← hp₂, ← hq₂]
    nlinarith only [hs]
  have hprod := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp) hq
  have hL := hprod.trans hbound
  have hsq := (sq_lt_sq₀ hprod.le hL.le).mpr hbound
  rw [mul_pow, mul_pow, hp₂, hq₂] at hsq
  exact ⟨hL, by nlinarith only [hsq]⟩

end SPR.N7
