import Mathlib.Tactic

/-!
# The tail quotient of the balanced contact layout

On the middle interval, each scaled secant of the three-pole quotient
increases with either endpoint. This certifies the one-turn comparison
from the first two late contacts to the fixed middle roots.
-/

namespace SPR.N7

noncomputable section

/-- The rational factor of the later price after removing two positive,
decreasing factors. -/
def balancedTailShape (r₁ r₂ r₃ c₁ i c₃ t : ℝ) : ℝ :=
  (t - c₁) * (t - i) * (c₃ - t) / ((t - r₁) * (t - r₂) * (r₃ - t))

private theorem tailShape_partialFractions {r₁ r₂ r₃ c₁ i c₃ : ℝ}
    (hr₁ : r₁ < r₂) (hr₂ : r₂ < r₃) :
    let A := (r₁ - c₁) * (r₁ - i) * (c₃ - r₁) / ((r₂ - r₁) * (r₃ - r₁))
    let D := (r₂ - c₁) * (r₂ - i) * (c₃ - r₂) / ((r₂ - r₁) * (r₃ - r₂))
    let E := (r₃ - c₁) * (r₃ - i) * (c₃ - r₃) / ((r₃ - r₁) * (r₃ - r₂))
    ∀ t, r₂ < t → t < r₃ → balancedTailShape r₁ r₂ r₃ c₁ i c₃ t =
      1 - A / (t - r₁) + D / (t - r₂) + E / (r₃ - t) := by
  dsimp only
  intro t ht₁ ht₂
  unfold balancedTailShape
  field_simp [(sub_pos.mpr hr₁).ne', (sub_pos.mpr hr₂).ne', (sub_pos.mpr (hr₁.trans hr₂)).ne',
    (sub_pos.mpr ht₁).ne', (sub_pos.mpr ht₂).ne', (sub_pos.mpr (hr₁.trans ht₁)).ne']
  ring

private theorem scaled_secant {r₁ r₂ r₃ C A D E x y : ℝ} (hr₁ : r₁ < r₂)
    (hx : r₂ < x) (hxy : x < y) (hy : y < r₃) :
    let g (t : ℝ) := C - A / (t - r₁) + D / (t - r₂) + E / (r₃ - t)
    (g y - g x) / (y - x) * ((x - r₂) * (y - r₂)) =
      A * ((x - r₂) / (x - r₁)) * ((y - r₂) / (y - r₁)) - D +
        E * ((x - r₂) / (r₃ - x)) * ((y - r₂) / (r₃ - y)) := by
  dsimp only
  field_simp [(sub_pos.mpr hx).ne', (sub_pos.mpr (hx.trans hxy)).ne',
    (sub_pos.mpr (hr₁.trans hx)).ne', (sub_pos.mpr (hr₁.trans (hx.trans hxy))).ne',
    (sub_pos.mpr hy).ne', (sub_pos.mpr (hxy.trans hy)).ne', (sub_pos.mpr hxy).ne']
  ring

private theorem left_factor_increasing {r₁ r₂ x y : ℝ} (hr₁ : r₁ < r₂) (hx : r₂ < x) (hxy : x < y) :
    (x - r₂) / (x - r₁) < (y - r₂) / (y - r₁) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hr₁.trans hx)) (sub_pos.mpr (hr₁.trans (hx.trans hxy)))).mpr
  nlinarith only [mul_pos (sub_pos.mpr hr₁) (sub_pos.mpr hxy)]

private theorem right_factor_increasing {r₂ r₃ x y : ℝ} (hx : r₂ < x) (hxy : x < y) (hy : y < r₃) :
    (x - r₂) / (r₃ - x) < (y - r₂) / (r₃ - y) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hy)) (sub_pos.mpr hy)).mpr
  nlinarith only [mul_pos (sub_pos.mpr (hx.trans (hxy.trans hy))) (sub_pos.mpr hxy)]

/-- A fixed drop in a three-pole quotient forces a strict drop across two
earlier points. The constant term cancels in every scaled secant. -/
theorem threePoleShape_falls_of_fixed_drop {r₁ r₂ r₃ C A D E e k f p : ℝ}
    (h₁₂ : r₁ < r₂) (h₂ : r₂ < e) (hek : e < k) (hkf : k < f)
    (hfp : f < p) (hp₃ : p < r₃) (hA : 0 < A) (hE : 0 < E) :
    let g (t : ℝ) := C - A / (t - r₁) + D / (t - r₂) + E / (r₃ - t)
    g p ≤ g k → g f < g e := by
  let g (t : ℝ) := C - A / (t - r₁) + D / (t - r₂) + E / (r₃ - t)
  let l (t : ℝ) := (t - r₂) / (t - r₁)
  let r (t : ℝ) := (t - r₂) / (r₃ - t)
  change g p ≤ g k → g f < g e
  intro hdrop
  have sec {x y : ℝ} (hx : r₂ < x) (hxy : x < y) (hy : y < r₃) :
      (g y - g x) / (y - x) * ((x - r₂) * (y - r₂)) = A * l x * l y - D + E * r x * r y :=
    scaled_secant h₁₂ hx hxy hy
  have hkp := hkf.trans hfp
  have h₂k := h₂.trans hek
  have h₂f := h₂k.trans hkf
  have h₂p := h₂f.trans hfp
  have hnonpos : A * l k * l p - D + E * r k * r p ≤ 0 := by
    rw [← sec h₂k hkp hp₃]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdrop)
      (sub_pos.mpr hkp).le) (mul_nonneg (sub_nonneg.mpr h₂k.le) (sub_nonneg.mpr h₂p.le))
  have hl : 0 < l k := div_pos (sub_pos.mpr h₂k) (sub_pos.mpr (h₁₂.trans h₂k))
  have hr : 0 < r k := div_pos (sub_pos.mpr h₂k) (sub_pos.mpr (hkp.trans hp₃))
  have hlₖ : l e < l k := left_factor_increasing h₁₂ h₂ hek
  have hrₖ : r e < r k := right_factor_increasing h₂ hek (hkp.trans hp₃)
  have hlₚ : l f < l p := left_factor_increasing h₁₂ h₂f hfp
  have hrₚ : r f < r p := right_factor_increasing h₂f hfp hp₃
  have hgl : A * l e * l k - D + E * r e * r k < 0 := by
    have hlₖₚ : l k < l p := left_factor_increasing h₁₂ h₂k hkp
    have hrₖₚ : r k < r p := right_factor_increasing h₂k hkp hp₃
    nlinarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlₖ hA) hl,
      mul_lt_mul_of_pos_left hlₖₚ (mul_pos hA hl),
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrₖ hE) hr,
      mul_lt_mul_of_pos_left hrₖₚ (mul_pos hE hr), hnonpos]
  have hgr : A * l k * l f - D + E * r k * r f < 0 := by
    linarith only [mul_lt_mul_of_pos_left hlₚ (mul_pos hA hl),
      mul_lt_mul_of_pos_left hrₚ (mul_pos hE hr), hnonpos]
  have fall {x y : ℝ} (hx : r₂ < x) (hxy : x < y) (hy : y < r₃)
      (h : A * l x * l y - D + E * r x * r y < 0) : g y < g x := by
    rw [← sec hx hxy hy] at h
    exact sub_neg.mp (neg_of_div_neg_left
      (Left.neg_of_mul_neg_left h (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr (hx.trans hxy).le)))
      (sub_pos.mpr hxy).le)
  exact (fall h₂k hkf (hfp.trans hp₃) hgr).trans (fall h₂ hek (hkp.trans hp₃) hgl)

/-- If the balanced rational factor has not risen by the second fixed
root, it falls strictly across the two earlier contacts. -/
theorem balancedTailShape_falls_of_fixed_drop {r₁ r₂ r₃ c₁ i c₃ e k f p : ℝ}
    (hr₁ : r₁ < c₁) (hr₁i : r₁ < i) (hc₁ : c₁ < r₂) (hi : i < r₂)
    (h₂ : r₂ < e) (hek : e < k) (hkf : k < f) (hfp : f < p) (hp₃ : p < r₃) (h₃ : r₃ < c₃)
    (hdrop : balancedTailShape r₁ r₂ r₃ c₁ i c₃ p ≤ balancedTailShape r₁ r₂ r₃ c₁ i c₃ k) :
    balancedTailShape r₁ r₂ r₃ c₁ i c₃ f < balancedTailShape r₁ r₂ r₃ c₁ i c₃ e := by
  let A := (r₁ - c₁) * (r₁ - i) * (c₃ - r₁) / ((r₂ - r₁) * (r₃ - r₁))
  let D := (r₂ - c₁) * (r₂ - i) * (c₃ - r₂) / ((r₂ - r₁) * (r₃ - r₂))
  let E := (r₃ - c₁) * (r₃ - i) * (c₃ - r₃) / ((r₃ - r₁) * (r₃ - r₂))
  let g (t : ℝ) := 1 - A / (t - r₁) + D / (t - r₂) + E / (r₃ - t)
  have h₁₂ := hr₁.trans hc₁
  have h₂₃ := h₂.trans (hek.trans (hkf.trans (hfp.trans hp₃)))
  have hA : 0 < A := by
    dsimp only [A]
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hr₁) (sub_neg.mpr hr₁i))
      (sub_pos.mpr (h₁₂.trans (h₂₃.trans h₃))))
      (mul_pos (sub_pos.mpr h₁₂) (sub_pos.mpr (h₁₂.trans h₂₃)))
  have hE : 0 < E := by
    dsimp only [E]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr (hc₁.trans h₂₃)) (sub_pos.mpr (hi.trans h₂₃)))
      (sub_pos.mpr h₃)) (mul_pos (sub_pos.mpr (h₁₂.trans h₂₃)) (sub_pos.mpr h₂₃))
  have eqG {t : ℝ} (h : r₂ < t) (h' : t < r₃) : balancedTailShape r₁ r₂ r₃ c₁ i c₃ t = g t :=
    tailShape_partialFractions h₁₂ h₂₃ t h h'
  have h₂k := h₂.trans hek
  have h₂f := h₂k.trans hkf
  have h₂p := h₂f.trans hfp
  rw [eqG h₂p hp₃, eqG h₂k (hkf.trans (hfp.trans hp₃))] at hdrop
  rw [eqG h₂f (hfp.trans hp₃), eqG h₂ (hek.trans (hkf.trans (hfp.trans hp₃)))]
  exact threePoleShape_falls_of_fixed_drop (C := 1) (D := D) h₁₂ h₂ hek hkf hfp hp₃ hA hE hdrop

/-- The one-end tail factor, whose partial fractions have zero constant part. -/
def twoPoleTailShape (r₁ r₂ r₃ c₁ i t : ℝ) : ℝ :=
  (t - c₁) * (t - i) / ((t - r₁) * (t - r₂) * (r₃ - t))

private theorem twoPoleTailShape_partialFractions {r₁ r₂ r₃ c₁ i : ℝ}
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃) :
    let A := (r₁ - c₁) * (r₁ - i) / ((r₂ - r₁) * (r₃ - r₁))
    let D := (r₂ - c₁) * (r₂ - i) / ((r₂ - r₁) * (r₃ - r₂))
    let E := (r₃ - c₁) * (r₃ - i) / ((r₃ - r₁) * (r₃ - r₂))
    ∀ t, r₂ < t → t < r₃ → twoPoleTailShape r₁ r₂ r₃ c₁ i t =
      0 - A / (t - r₁) + D / (t - r₂) + E / (r₃ - t) := by
  dsimp only
  intro t ht₂ ht₃
  unfold twoPoleTailShape
  field_simp [(sub_pos.mpr h₁₂).ne', (sub_pos.mpr h₂₃).ne', (sub_pos.mpr (h₁₂.trans h₂₃)).ne',
    (sub_pos.mpr ht₂).ne', (sub_pos.mpr ht₃).ne', (sub_pos.mpr (h₁₂.trans ht₂)).ne']
  ring

/-- With two positive reference poles the strict late contact comparison
forces the tail factor to rise at the two fixed nodes. -/
theorem twoPoleTailShape_rises_of_two_contacts {r₁ r₂ r₃ c₁ i e k f p ξe ξf : ℝ}
    (hr₁ : r₁ < c₁) (hr₁i : r₁ < i) (hc₁ : c₁ < r₂) (hi : i < r₂)
    (h₂ : r₂ < e) (hek : e < k) (hkf : k < f) (hfp : f < p) (hp₃ : p < r₃)
    (hξe : 0 < ξe) (hξ : ξf ≤ ξe)
    (hg : twoPoleTailShape r₁ r₂ r₃ c₁ i e * ξe < twoPoleTailShape r₁ r₂ r₃ c₁ i f * ξf) :
    twoPoleTailShape r₁ r₂ r₃ c₁ i k < twoPoleTailShape r₁ r₂ r₃ c₁ i p := by
  by_contra! hdrop
  let A := (r₁ - c₁) * (r₁ - i) / ((r₂ - r₁) * (r₃ - r₁))
  let D := (r₂ - c₁) * (r₂ - i) / ((r₂ - r₁) * (r₃ - r₂))
  let E := (r₃ - c₁) * (r₃ - i) / ((r₃ - r₁) * (r₃ - r₂))
  let g (t : ℝ) := 0 - A / (t - r₁) + D / (t - r₂) + E / (r₃ - t)
  have h₁₂ := hr₁.trans hc₁
  have h₂k := h₂.trans hek
  have h₂f := h₂k.trans hkf
  have hf₃ := hfp.trans hp₃
  have h₂₃ := h₂f.trans hf₃
  have hA : 0 < A := div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hr₁) (sub_neg.mpr hr₁i))
    (mul_pos (sub_pos.mpr h₁₂) (sub_pos.mpr (h₁₂.trans h₂₃)))
  have hE : 0 < E := div_pos (mul_pos (sub_pos.mpr (hc₁.trans h₂₃)) (sub_pos.mpr (hi.trans h₂₃)))
    (mul_pos (sub_pos.mpr (h₁₂.trans h₂₃)) (sub_pos.mpr h₂₃))
  have hGpos : 0 ≤ twoPoleTailShape r₁ r₂ r₃ c₁ i f := by
    unfold twoPoleTailShape
    exact (div_pos (mul_pos (sub_pos.mpr (hc₁.trans h₂f)) (sub_pos.mpr (hi.trans h₂f)))
      (mul_pos (mul_pos (sub_pos.mpr (h₁₂.trans h₂f)) (sub_pos.mpr h₂f)) (sub_pos.mpr hf₃))).le
  have eqG {t : ℝ} (h : r₂ < t) (h' : t < r₃) : twoPoleTailShape r₁ r₂ r₃ c₁ i t = g t :=
    twoPoleTailShape_partialFractions h₁₂ h₂₃ t h h'
  rw [eqG (h₂f.trans hfp) hp₃, eqG h₂k (hkf.trans hf₃)] at hdrop
  have hfall : g f < g e :=
    threePoleShape_falls_of_fixed_drop (C := 0) (D := D) h₁₂ h₂ hek hkf hfp hp₃ hA hE hdrop
  rw [← eqG h₂f hf₃, ← eqG h₂ (hek.trans (hkf.trans hf₃))] at hfall
  exact hg.not_ge ((mul_le_mul_of_nonneg_left hξ hGpos).trans
    (mul_lt_mul_of_pos_right hfall hξe).le)

/-- The growth required by the two contacts is impossible if the rational
factor has fallen and the other positive factor has decreased. -/
theorem balancedTailShape_rises_of_two_contacts {r₁ r₂ r₃ c₁ i c₃ e k f p ξe ξf : ℝ}
    (hr₁ : r₁ < c₁) (hr₁i : r₁ < i) (hc₁ : c₁ < r₂) (hi : i < r₂)
    (h₂ : r₂ < e) (hek : e < k) (hkf : k < f) (hfp : f < p) (hp₃ : p < r₃) (h₃ : r₃ < c₃)
    (hξe : 0 < ξe) (hξ : ξf ≤ ξe)
    (hg : balancedTailShape r₁ r₂ r₃ c₁ i c₃ e * ξe <
      balancedTailShape r₁ r₂ r₃ c₁ i c₃ f * ξf) :
    balancedTailShape r₁ r₂ r₃ c₁ i c₃ k < balancedTailShape r₁ r₂ r₃ c₁ i c₃ p := by
  by_contra! hdrop
  have hfall := balancedTailShape_falls_of_fixed_drop hr₁ hr₁i hc₁ hi h₂ hek hkf hfp hp₃ h₃ hdrop
  have h₂f := h₂.trans (hek.trans hkf)
  have hf₃ := hfp.trans hp₃
  have hG : 0 ≤ balancedTailShape r₁ r₂ r₃ c₁ i c₃ f := by
    unfold balancedTailShape
    exact (div_pos (mul_pos (mul_pos (sub_pos.mpr (hc₁.trans h₂f)) (sub_pos.mpr (hi.trans h₂f)))
      (sub_pos.mpr (hf₃.trans h₃)))
      (mul_pos (mul_pos (sub_pos.mpr (hr₁.trans (hc₁.trans h₂f))) (sub_pos.mpr h₂f))
        (sub_pos.mpr hf₃))).le
  exact hg.not_ge ((mul_le_mul_of_nonneg_left hξ hG).trans
    (mul_lt_mul_of_pos_right hfall hξe).le)

private theorem falling_linear_ratio {a b x y : ℝ} (hab : a < b) (hbx : b < x) (hxy : x < y) :
    (y - a) / (y - b) < (x - a) / (x - b) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hbx.trans hxy)) (sub_pos.mpr hbx)).mpr
  nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hxy)]

/-- At the two fixed nodes the actual even product gives a strictly
decreasing envelope. The retained reference factor is positive and
nonincreasing, which also allows a constant factor. -/
theorem tailShape_forces_residual_drop {H φ : ℝ → ℝ}
    {r₁ r₂ r₃ c₁ i f₁ f₂ u v k p z m ℓ : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂k : r₂ < k) (hkp : k < p) (hpr₃ : p < r₃)
    (hφp : 0 < φ p) (hφ : φ p ≤ φ k)
    (hc₁u : c₁ < u) (hf₁u : f₁ < u) (hiv : i < v) (hf₂v : f₂ < v)
    (huv : u < v) (hvk : v < k) (hpz : p < z) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hspec : ∀ t ∈ ({k, p} : Set ℝ),
      m * ((t - u) ^ 2 * (t - v) ^ 2 * H t) =
        ℓ * ((t - r₁) * (t - r₂) * (r₃ - t)) * ((t - f₁) * (t - f₂) * (z - t)))
    (hrise : (k - c₁) * (k - i) * φ k / ((k - r₁) * (k - r₂) * (r₃ - k)) <
      (p - c₁) * (p - i) * φ p / ((p - r₁) * (p - r₂) * (r₃ - p))) : H p < H k := by
  let G (t : ℝ) := (t - c₁) * (t - i) * φ t / ((t - r₁) * (t - r₂) * (r₃ - t))
  let P (t : ℝ) := ((t - c₁) / (t - u)) * ((t - f₁) / (t - u)) *
    ((t - i) / (t - v)) * ((t - f₂) / (t - v)) * (z - t) * φ t
  have hc₁k := hc₁u.trans (huv.trans hvk)
  have hik := hiv.trans hvk
  have huvₖ := huv.trans hvk
  have hf₁k := hf₁u.trans huvₖ
  have hf₂k := hf₂v.trans hvk
  have hGpos : 0 < G k := by
    unfold G
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hc₁k) (sub_pos.mpr hik)) (hφp.trans_le hφ))
      (mul_pos (mul_pos (sub_pos.mpr (hr₁₂.trans hr₂k)) (sub_pos.mpr hr₂k)) (sub_pos.mpr (hkp.trans hpr₃)))
  have hpH : 0 < H p := by
    have he := hspec p (by simp)
    have hpden : 0 < (p - r₁) * (p - r₂) * (r₃ - p) :=
      mul_pos (mul_pos (sub_pos.mpr ((hr₁₂.trans hr₂k).trans hkp)) (sub_pos.mpr (hr₂k.trans hkp)))
        (sub_pos.mpr hpr₃)
    have hpos : 0 < m * ((p - u) ^ 2 * (p - v) ^ 2 * H p) := by
      rw [he]
      exact mul_pos (mul_pos hℓ hpden) (mul_pos (mul_pos (sub_pos.mpr (hf₁k.trans hkp))
        (sub_pos.mpr (hf₂k.trans hkp))) (sub_pos.mpr hpz))
    rw [← mul_assoc] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  have comp (t : ℝ) (ht : t ∈ ({k, p} : Set ℝ)) : G t * H t = (ℓ / m) * P t := by
    have hcases : t = k ∨ t = p := by simpa using ht
    have hkt : k ≤ t := hcases.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ hkp.le)
    have htp : t ≤ p := hcases.elim (fun h ↦ h ▸ hkp.le) (fun h ↦ h ▸ le_rfl)
    have htu := huvₖ.trans_le hkt
    have htv := hvk.trans_le hkt
    have htr₁ := (hr₁₂.trans hr₂k).trans_le hkt
    have htr₂ := hr₂k.trans_le hkt
    have htr₃ := htp.trans_lt hpr₃
    have hprod : m * ((t - u)^2 * (t - v)^2) ≠ 0 := by
      exact mul_ne_zero hm.ne' (mul_ne_zero (sq_pos_of_pos (sub_pos.mpr htu)).ne'
        (sq_pos_of_pos (sub_pos.mpr htv)).ne')
    have hform := hspec t ht
    rw [← mul_assoc] at hform
    have he : H t = ℓ * ((t - r₁) * (t - r₂) * (r₃ - t)) * ((t - f₁) * (t - f₂) * (z - t)) /
        (m * ((t - u)^2 * (t - v)^2)) := (eq_div_iff hprod).mpr (by rw [mul_comm, hform])
    rw [he]
    dsimp only [G, P]
    field_simp [hm.ne', (sub_pos.mpr htu).ne', (sub_pos.mpr htv).ne', (sub_pos.mpr htr₁).ne',
      (sub_pos.mpr htr₂).ne', (sub_pos.mpr htr₃).ne']
  have hP : P p < P k := by
    have hl₁ := falling_linear_ratio hc₁u huvₖ hkp
    have hl₂ := falling_linear_ratio hf₁u huvₖ hkp
    have hl₃ := falling_linear_ratio hiv hvk hkp
    have hl₄ := falling_linear_ratio hf₂v hvk hkp
    have hp₁ := (div_pos (sub_pos.mpr (hc₁k.trans hkp)) (sub_pos.mpr (huvₖ.trans hkp))).le
    have hp₂ := div_pos (sub_pos.mpr (hf₁k.trans hkp)) (sub_pos.mpr (huvₖ.trans hkp))
    have hp₃ := div_pos (sub_pos.mpr (hik.trans hkp)) (sub_pos.mpr (hvk.trans hkp))
    have hp₄ := div_pos (sub_pos.mpr (hf₂k.trans hkp)) (sub_pos.mpr (hvk.trans hkp))
    have hprod₁ := mul_lt_mul hl₁ hl₂.le hp₂ (hp₁.trans hl₁.le)
    have hprod₂ := mul_lt_mul hprod₁ hl₃.le hp₃
      (mul_nonneg (hp₁.trans hl₁.le) (hp₂.le.trans hl₂.le))
    have hprod₃ := mul_lt_mul hprod₂ hl₄.le hp₄
      (mul_nonneg (mul_nonneg (hp₁.trans hl₁.le) (hp₂.le.trans hl₂.le)) (hp₃.le.trans hl₃.le))
    have hrprod : 0 ≤ ((k - c₁) / (k - u)) * ((k - f₁) / (k - u)) *
        ((k - i) / (k - v)) * ((k - f₂) / (k - v)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hp₁.trans hl₁.le) (hp₂.le.trans hl₂.le))
        (hp₃.le.trans hl₃.le)) (hp₄.le.trans hl₄.le)
    have hprod₄ := mul_lt_mul hprod₃ (sub_le_sub_left hkp.le _) (sub_pos.mpr hpz) hrprod
    exact mul_lt_mul hprod₄ hφ hφp (mul_nonneg hrprod (sub_nonneg.mpr (hkp.trans hpz).le))
  by_contra! hH
  have hwrong : G k * H k < G p * H p :=
    (mul_le_mul_of_nonneg_left hH hGpos.le).trans_lt (mul_lt_mul_of_pos_right hrise hpH)
  rw [comp k (by simp), comp p (by simp)] at hwrong
  exact hwrong.not_ge (mul_le_mul_of_nonneg_left hP.le (div_nonneg hℓ.le hm.le))

/-- A rise of the balanced tail quotient forces the same cubic residual
to drop between the fixed nodes. -/
theorem balancedTailShape_forces_residual_drop {H : ℝ → ℝ}
    {r₁ r₂ r₃ c₁ i c₃ f₁ f₂ u v k p z m ℓ : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂k : r₂ < k) (hkp : k < p) (hpr₃ : p < r₃) (hpc₃ : p < c₃)
    (hc₁u : c₁ < u) (hf₁u : f₁ < u) (hiv : i < v) (hf₂v : f₂ < v)
    (huv : u < v) (hvk : v < k) (hpz : p < z) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hspec : ∀ t ∈ ({k, p} : Set ℝ),
      m * ((t - u) ^ 2 * (t - v) ^ 2 * H t) =
        ℓ * ((t - r₁) * (t - r₂) * (r₃ - t)) * ((t - f₁) * (t - f₂) * (z - t)))
    (hrise : balancedTailShape r₁ r₂ r₃ c₁ i c₃ k < balancedTailShape r₁ r₂ r₃ c₁ i c₃ p) :
    H p < H k := by
  exact tailShape_forces_residual_drop (φ := fun t ↦ c₃ - t) hr₁₂ hr₂k hkp hpr₃
    (sub_pos.mpr hpc₃) (sub_le_sub_left hkp.le _) hc₁u hf₁u hiv hf₂v huv hvk hpz hm hℓ hspec hrise

/-- A rise of the one-end tail quotient forces the residual of degree
at most two to drop at the same fixed nodes. -/
theorem twoPoleTailShape_forces_residual_drop {H : ℝ → ℝ}
    {r₁ r₂ r₃ c₁ i f₁ f₂ u v k p z ℓ : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂k : r₂ < k) (hkp : k < p) (hpr₃ : p < r₃)
    (hc₁u : c₁ < u) (hf₁u : f₁ < u) (hiv : i < v) (hf₂v : f₂ < v)
    (huv : u < v) (hvk : v < k) (hpz : p < z) (hℓ : 0 < ℓ)
    (hspec : ∀ t ∈ ({k, p} : Set ℝ), (t - u) ^ 2 * (t - v) ^ 2 * H t =
      ℓ * ((t - r₁) * (t - r₂) * (r₃ - t)) * ((t - f₁) * (t - f₂) * (z - t)))
    (hrise : twoPoleTailShape r₁ r₂ r₃ c₁ i k < twoPoleTailShape r₁ r₂ r₃ c₁ i p) :
    H p < H k := by
  exact tailShape_forces_residual_drop (m := 1) (φ := fun _ ↦ 1) hr₁₂ hr₂k hkp hpr₃
    zero_lt_one le_rfl hc₁u hf₁u hiv hf₂v huv hvk hpz zero_lt_one hℓ
    (by simpa only [one_mul] using hspec) (by simpa only [twoPoleTailShape, mul_one] using hrise)

end

end SPR.N7
