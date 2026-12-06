import SPR.N7.ProjectiveOddWidth
import SPR.N7.TwoExchangeSpectra

/-!
# Change of coordinates for the saturated lower corner

The interval `(b,w)` is sent to the positive line. The ordinary odd
width homogenizes to a quadratic. The cleared spectrum identity keeps
the same positive multiplier at both upper contacts.
-/

namespace SPR.N7

open Polynomial SPR.General
open scoped Topology

noncomputable section

/-- The inverse coordinate for the interval `(b,w)`. -/
def contactChart (b w x : ℝ) : ℝ := (b + w * x) / (1 + x)

/-- The linear coefficient of the homogenized odd width in this chart. -/
def contactChartWidthMiddle (K : Box 7) (b w : ℝ) : ℝ :=
  2 * width K 1 + (b + w) * width K 3 + 2 * b * w * width K 5

theorem contactChartWidthMiddle_nonneg (K : Box 7) {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) :
    0 ≤ contactChartWidthMiddle K b w := by
  unfold contactChartWidthMiddle
  have h₁ := width_nonneg K 1
  have h₃ := width_nonneg K 3
  have h₅ := width_nonneg K 5
  positivity

/-- Homogenization uses the actual ordinary widths, including any zero coefficients. -/
theorem oddWidth_contactChart (K : Box 7) {b w x : ℝ} (hx : 0 < x) :
    (oddWidth K).eval (contactChart b w x) =
      ((oddWidth K).eval w * x^2 + contactChartWidthMiddle K b w * x + (oddWidth K).eval b) /
        (1 + x)^2 := by
  simp only [oddWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow, contactChart,
    contactChartWidthMiddle]
  field_simp [(add_pos zero_lt_one hx).ne']
  ring

private theorem contactChart_sub {b w x z : ℝ} (hx : 1 + x ≠ 0) (hz : w - z ≠ 0) :
    contactChart b w x - z = (w - z) * (x - (z - b) / (w - z)) / (1 + x) := by
  unfold contactChart
  field_simp [hx, hz]
  ring

private theorem contactChart_sub_add {b w x z : ℝ} (hx : 1 + x ≠ 0) (hz : w - z ≠ 0) :
    contactChart b w x - z = (w - z) * (x + (b - z) / (w - z)) / (1 + x) := by
  rw [contactChart_sub hx hz, ← neg_sub z b, neg_div]
  ring

/-- The saturated lower spectrum and the upper denominator of its
projective ratio differ by one function and one common positive scalar. -/
theorem contactChart_cleared_spectrum {V L : ℝ[X]} {f : ℝ → ℝ}
    {a b c₁ c₂ w c₃ β : ℝ} (ha : 0 < a) (hab : a < b) (hbC : b < c₁)
    (hcc : c₁ < c₂) (hcw : c₂ < w) (hwc : w < c₃) (hβ : 0 < β)
    (hL : ∀ t, L.eval t = (t + β) * (t - a)^2 * (t - b)^2 * (t - w)^2)
    (hf : ∀ x, 0 < x → V.eval (contactChart b w x) * f x = x^2 / (1 + x)^2) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : ℝ, 0 < x →
      let t := contactChart b w x
      let fs := [((b - a) / (w - a), b / w), ((b - a) / (w - a), 1),
        ((b + β) / (w + β), (c₃ - b) / (c₃ - w))]
      let g := projectiveFactors fs f
      (-(referenceQuartic c₁ c₂ c₃).eval t * V.eval t * g x =
        L.eval t * (k * (x - (c₁ - b) / (w - c₁)) * ((c₂ - b) / (w - c₂) - x))) := by
  let n := (w + β) * (w - a)^2 * (w - b)^4
  let d := w * (w - c₁) * (w - c₂) * (c₃ - w)
  have hb := ha.trans hab
  have hbw := hbC.trans (hcc.trans hcw)
  have hw := hb.trans hbw
  have hn : 0 < n := mul_pos (mul_pos (add_pos hw hβ)
    (sq_pos_of_pos (sub_pos.mpr (hab.trans hbw)))) (pow_pos (sub_pos.mpr hbw) 4)
  have hd : 0 < d := mul_pos (mul_pos (mul_pos hw (sub_pos.mpr (hcc.trans hcw)))
    (sub_pos.mpr hcw)) (sub_pos.mpr hwc)
  refine ⟨d / n, div_pos hd hn, ?_⟩
  intro x hx
  let t := contactChart b w x
  let α := (b - a) / (w - a)
  let γ := b / w
  let δ := (b + β) / (w + β)
  let η := (c₃ - b) / (c₃ - w)
  let p := (c₁ - b) / (w - c₁)
  let q := (c₂ - b) / (w - c₂)
  have hx₁ := (add_pos zero_lt_one hx).ne'
  have ht₀ : t = w * (x + γ) / (1 + x) := by
    dsimp only [t, contactChart, γ]
    field_simp [hw.ne']
    ring
  have hta : t - a = (w - a) * (x + α) / (1 + x) :=
    contactChart_sub_add hx₁ (sub_pos.mpr (hab.trans hbw)).ne'
  have htb : t - b = (w - b) * x / (1 + x) := by
    rw [contactChart_sub hx₁ (sub_pos.mpr hbw).ne', sub_self, zero_div, sub_zero]
  have htw : t - w = (b - w) / (1 + x) := by
    dsimp only [t, contactChart]
    field_simp [hx₁]
    ring
  have htβ : t + β = (w + β) * (x + δ) / (1 + x) := by
    simpa only [sub_neg_eq_add] using
      (contactChart_sub_add (b := b) (z := -β) hx₁ (by rw [sub_neg_eq_add]; positivity))
  have ht₁ : t - c₁ = (w - c₁) * (x - p) / (1 + x) :=
    contactChart_sub hx₁ (sub_pos.mpr (hcc.trans hcw)).ne'
  have ht₂ : c₂ - t = (w - c₂) * (q - x) / (1 + x) := by
    have h := contactChart_sub (b := b) (x := x) (z := c₂) hx₁ (sub_pos.mpr hcw).ne'
    change t - c₂ = (w - c₂) * (x - q) / (1 + x) at h
    rw [← neg_sub, h, ← neg_div, ← mul_neg, neg_sub]
  have ht₃ : c₃ - t = (c₃ - w) * (x + η) / (1 + x) := by
    dsimp only [t, contactChart, η]
    field_simp [hx₁, (sub_pos.mpr hwc).ne']
    ring
  have hLn : L.eval t = n * (x + δ) * (x + α)^2 * x^2 / (1 + x)^7 := by
    rw [hL, htβ, hta, htb, htw]
    dsimp only [n]
    generalize (x + δ) = m
    generalize (x + α) = l
    field_simp [hx₁]
    ring
  have hTd : -(referenceQuartic c₁ c₂ c₃).eval t =
      d * (x + γ) * (x - p) * (q - x) * (x + η) / (1 + x)^4 := by
    rw [referenceQuartic_eval, show -(t * (c₁ - t) * (c₂ - t) * (c₃ - t)) =
      t * (t - c₁) * (c₂ - t) * (c₃ - t) by ring, ht₁, ht₂, ht₃, ht₀]
    dsimp only [d]
    generalize (x + γ) = m₁
    generalize (x - p) = m₂
    generalize (q - x) = m₃
    generalize (x + η) = m₄
    field_simp [hx₁]
  let m := ((x + α) / (x + γ)) * (((x + α) / (x + 1)) * ((x + δ) / (x + η)))
  change -(referenceQuartic c₁ c₂ c₃).eval t * V.eval t *
    (((x + α) / (x + γ)) * (((x + α) / (x + 1)) * (((x + δ) / (x + η)) * f x))) =
      L.eval t * ((d / n) * (x - p) * (q - x))
  have hfactor : -(referenceQuartic c₁ c₂ c₃).eval t * V.eval t *
      (((x + α) / (x + γ)) * (((x + α) / (x + 1)) * (((x + δ) / (x + η)) * f x))) =
      -(referenceQuartic c₁ c₂ c₃).eval t * (V.eval t * f x) * m := by
    dsimp only [m]
    ring
  have hγ : 0 < γ := div_pos hb hw
  have hη : 0 < η := div_pos (sub_pos.mpr (hbw.trans hwc)) (sub_pos.mpr hwc)
  rw [hfactor, hf x hx, hLn, hTd]
  dsimp only [m]
  have hx₁' := (add_pos hx zero_lt_one).ne'
  field_simp [hn.ne', hx₁, hx₁', (add_pos hx hγ).ne', (add_pos hx hη).ne']
  ring

private theorem chart_coordinate_lt {b w x y : ℝ} (hbw : b < w) (hxy : x < y) (hyw : y < w) :
    (x - b) / (w - x) < (y - b) / (w - y) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hyw)) (sub_pos.mpr hyw)).mpr
  nlinarith only [mul_pos (sub_pos.mpr hbw) (sub_pos.mpr hxy)]

/-- The inverse chart returns the original squared frequency. -/
theorem contactChart_at_coordinate {b w t : ℝ} (hbw : b < w) (htw : t < w) :
    contactChart b w ((t - b) / (w - t)) = t := by
  have hden : 1 + (t - b) / (w - t) = (w - b) / (w - t) := by
    field_simp [(sub_pos.mpr htw).ne']
    ring
  rw [contactChart, hden]
  field_simp [(sub_pos.mpr htw).ne', (sub_pos.mpr hbw).ne']
  ring

/-- The two middle contacts share one concave quadratic after the change of
coordinates. The base factor is determined by the actual ordinary width. -/
theorem contactChart_quadratic_contacts {V L Q : ℝ[X]} {f : ℝ → ℝ}
    {a b c₁ u v c₂ w c₃ β : ℝ} (ha : 0 < a) (hab : a < b) (hbC : b < c₁)
    (hcu : c₁ < u) (huv : u < v) (hvc : v < c₂) (hcw : c₂ < w)
    (hwc : w < c₃) (hβ : 0 < β)
    (hL : ∀ t, L.eval t = (t + β) * (t - a)^2 * (t - b)^2 * (t - w)^2)
    (hQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hW : ∀ t, 0 < t → 0 < V.eval t)
    (hf : ∀ x, 0 < x → V.eval (contactChart b w x) * f x = x^2 / (1 + x)^2) :
    let U := (u - b) / (w - u)
    let J := (v - b) / (w - v)
    let p := (c₁ - b) / (w - c₁)
    let q := (c₂ - b) / (w - c₂)
    let fs := [((b - a) / (w - a), b / w), ((b - a) / (w - a), 1),
      ((b + β) / (w + β), (c₃ - b) / (c₃ - w))]
    let g := projectiveFactors fs f
    0 < U ∧ U < J ∧ (∀ e ∈ fs, 0 < e.1 ∧ e.1 < e.2) ∧
      ∃ k : ℝ, 0 < k ∧ ∀ x ∈ ({U, J} : Set ℝ),
        g x = k * (x - p) * (q - x) ∧ ∀ᶠ t in 𝓝 x, k * (t - p) * (q - t) ≤ g t := by
  let α := (b - a) / (w - a)
  let γ := b / w
  let δ := (b + β) / (w + β)
  let η := (c₃ - b) / (c₃ - w)
  let p := (c₁ - b) / (w - c₁)
  let q := (c₂ - b) / (w - c₂)
  let U := (u - b) / (w - u)
  let J := (v - b) / (w - v)
  let fs := [(α, γ), (α, 1), (δ, η)]
  let g := projectiveFactors fs f
  have hcc := hcu.trans (huv.trans hvc)
  have hb := ha.trans hab
  have hbw := hbC.trans (hcc.trans hcw)
  have hw := hb.trans hbw
  have hp := div_pos (sub_pos.mpr hbC) (sub_pos.mpr (hcc.trans hcw))
  have hpU : p < U := chart_coordinate_lt hbw hcu ((huv.trans hvc).trans hcw)
  have hUJ : U < J := chart_coordinate_lt hbw huv (hvc.trans hcw)
  have hJq : J < q := chart_coordinate_lt hbw hvc hcw
  have hposα : 0 < α := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbw))
  have hαγ : α < γ := by
    apply (div_lt_div_iff₀ (sub_pos.mpr (hab.trans hbw)) hw).mpr
    nlinarith only [mul_pos ha (sub_pos.mpr hbw)]
  have hα₁ : α < 1 := (div_lt_one (sub_pos.mpr (hab.trans hbw))).mpr (sub_lt_sub_right hbw a)
  have hposδ : 0 < δ := div_pos (add_pos hb hβ) (add_pos hw hβ)
  have hδ₁ : δ < 1 := (div_lt_one (add_pos hw hβ)).mpr (by linarith only [hbw])
  have h₁η : 1 < η := (lt_div_iff₀ (sub_pos.mpr hwc)).mpr (by linarith only [hbw])
  have hfs (e : ℝ × ℝ) (he : e ∈ fs) : 0 < e.1 ∧ e.1 < e.2 := by
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hposα, hαγ⟩
    · exact ⟨hposα, hα₁⟩
    · exact ⟨hposδ, hδ₁.trans h₁η⟩
  obtain ⟨k, hk, hiden⟩ := contactChart_cleared_spectrum ha hab hbC hcc hcw hwc hβ hL hf
  have hspec (x : ℝ) (hpx : p < x) (hxq : x < q) :
      let t := contactChart b w x
      let P := k * (x - p) * (q - x)
      P ≤ g x ∧ (Q.eval t = 0 → g x = P) := by
    let t := contactChart b w x
    let P := k * (x - p) * (q - x)
    have hx := hp.trans hpx
    have hx₁ := add_pos zero_lt_one hx
    have ht₁ : c₁ < t := by
      apply sub_pos.mp
      rw [contactChart_sub hx₁.ne' (sub_pos.mpr (hcc.trans hcw)).ne']
      exact div_pos (mul_pos (sub_pos.mpr (hcc.trans hcw)) (sub_pos.mpr hpx)) hx₁
    have ht₂ : t < c₂ := by
      apply sub_neg.mp
      rw [contactChart_sub hx₁.ne' (sub_pos.mpr hcw).ne']
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hcw) (sub_neg.mpr hxq)) hx₁
    have ht := (hb.trans hbC).trans ht₁
    let den := -(referenceQuartic c₁ c₂ c₃).eval t * V.eval t
    have hden : 0 < den := by
      dsimp only [den]
      rw [referenceQuartic_eval]
      exact mul_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg ht (sub_neg.mpr ht₁)) (sub_pos.mpr ht₂))
        (sub_pos.mpr (ht₂.trans (hcw.trans hwc))))) (hW t ht)
    have hP : 0 < P := mul_pos (mul_pos hk (sub_pos.mpr hpx)) (sub_pos.mpr hxq)
    have he : den * g x = L.eval t * P := hiden x hx
    have hQrel : Q.eval t = L.eval t - den := by
      rw [hdiff t ht.le]
      dsimp only [den]
      ring
    have hle : den ≤ L.eval t := by linarith only [hQrel, hQ t ht.le]
    change P ≤ g x ∧ (Q.eval t = 0 → g x = P)
    constructor
    · apply le_of_mul_le_mul_left _ hden
      rw [he]
      exact mul_le_mul_of_nonneg_right hle hP.le
    · intro hz
      have heq : L.eval t = den := by linarith only [hQrel, hz]
      rw [heq] at he
      exact mul_left_cancel₀ hden.ne' he
  have hcont (x : ℝ) (hx : x ∈ ({U, J} : Set ℝ)) :
      g x = k * (x - p) * (q - x) ∧ ∀ᶠ t in 𝓝 x, k * (t - p) * (q - t) ≤ g t := by
    have hx' : x = U ∨ x = J := by simpa using hx
    have hpx : p < x := hx'.elim (fun h ↦ h ▸ hpU) (fun h ↦ h ▸ hpU.trans hUJ)
    have hxq : x < q := hx'.elim (fun h ↦ h ▸ hUJ.trans hJq) (fun h ↦ h ▸ hJq)
    have hQx : Q.eval (contactChart b w x) = 0 := by
      rcases hx' with rfl | rfl
      · rw [show U = (u - b) / (w - u) from rfl, contactChart_at_coordinate hbw
          ((huv.trans hvc).trans hcw), hQu]
      · rw [show J = (v - b) / (w - v) from rfl, contactChart_at_coordinate hbw (hvc.trans hcw), hQv]
    refine ⟨(hspec x hpx hxq).2 hQx, ?_⟩
    filter_upwards [Ioo_mem_nhds hpx hxq] with t ht
    exact (hspec t ht.1 ht.2).1
  exact ⟨hp.trans hpU, hUJ, hfs, k, hk, hcont⟩

/-- The two upper contacts and the three saturated lower contacts force
the strict price relation in the original squared-frequency coordinate. -/
theorem oddWidth_projective_price_of_spectra {K : Box 7} {L Q : ℝ[X]}
    {a b c₁ u v c₂ z w c₃ β : ℝ} (ha : 0 < a) (hab : a < b) (hbC : b < c₁)
    (hcu : c₁ < u) (huv : u < v) (hvc : v < c₂) (hcz : c₂ < z) (hzw : z ≤ w)
    (hwc : w < c₃) (hβ : 0 < β)
    (hL : ∀ t, L.eval t = (t + β) * (t - a)^2 * (t - b)^2 * (t - w)^2)
    (hQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic c₁ c₂ c₃).eval t * (oddWidth K).eval t)
    (hW : ∀ t, 0 < t → 0 < (oddWidth K).eval t) :
    (oddWidth K).eval b / ((u - b) * (v - b)) < (oddWidth K).eval z / ((z - u) * (z - v)) := by
  let V := oddWidth K
  let D := contactChartWidthMiddle K b w
  let f := projectiveBase (V.eval w) D (V.eval b)
  have hb := ha.trans hab
  have hcw := hcz.trans_le hzw
  have hw := hb.trans (hbC.trans (hcu.trans (huv.trans (hvc.trans hcw))))
  have hD : 0 ≤ D := contactChartWidthMiddle_nonneg K hb.le hw.le
  have hf (x : ℝ) (hx : 0 < x) : V.eval (contactChart b w x) * f x = x^2 / (1 + x)^2 := by
    have hden : 0 < V.eval w * x^2 + D * x + V.eval b :=
      add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (hW w hw).le (sq_nonneg _))
        (mul_nonneg hD hx.le)) (hW b hb)
    change V.eval (contactChart b w x) * (x^2 / (V.eval w * x^2 + D * x + V.eval b)) = _
    rw [oddWidth_contactChart K hx]
    change ((V.eval w * x^2 + D * x + V.eval b) / (1 + x)^2) *
      (x^2 / (V.eval w * x^2 + D * x + V.eval b)) = _
    generalize V.eval w * x^2 + D * x + V.eval b = d at hden ⊢
    field_simp [hden.ne', (add_pos zero_lt_one hx).ne']
  obtain ⟨hU, hUJ, hfs, k, hk, hcont⟩ :=
    contactChart_quadratic_contacts ha hab hbC hcu huv hvc hcw hwc hβ hL hQ hQu hQv hdiff hW hf
  have hprice := projectiveBase_price_of_quadratic_contacts (hW w hw) hD (hW b hb)
    hU hUJ hk (by simp) hfs hcont
  exact oddWidth_projective_price hb.le (hbC.trans hcu) huv (hvc.trans hcz) hzw hprice

/-- Two nonnegative spectra whose difference is (A V) cannot share
a positive zero where (A) has a simple zero and the width (V) is positive. -/
theorem upper_spectrum_pos_at_simple_width_gate {A V L Q : ℝ[X]} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hA₂ : A.eval t₀ = 0) (hA' : A.derivative.eval t₀ ≠ 0)
    (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t) (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + A.eval t * V.eval t)
    (hW : 0 < V.eval t₀) : 0 < Q.eval t₀ := by
  by_contra! hn
  have hzQ : Q.eval t₀ = 0 := le_antisymm hn (hnQ t₀ ht₀.le)
  have hzL : L.eval t₀ = 0 := by
    have h := hdiff t₀ ht₀.le
    change Q.eval t₀ = L.eval t₀ + A.eval t₀ * V.eval t₀ at h
    rwa [hzQ, hA₂, zero_mul, add_zero, eq_comm] at h
  have hzero {P : ℝ[X]} (hp : ∀ t, 0 ≤ t → 0 ≤ P.eval t) (he : P.eval t₀ = 0) :
      P.derivative.eval t₀ = 0 := by
    have hmin : IsLocalMin (fun t ↦ P.eval t) t₀ := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      rw [he]
      exact hp t ht.le
    exact hmin.hasDerivAt_eq_zero (P.hasDerivAt t₀)
  have hs := (L.hasDerivAt t₀).add ((A.hasDerivAt t₀).mul (V.hasDerivAt t₀))
  have he : (fun t ↦ Q.eval t) =ᶠ[𝓝 t₀] fun t ↦ L.eval t + A.eval t * V.eval t := by
    filter_upwards [Ioi_mem_nhds ht₀] with t ht
    exact hdiff t ht.le
  have h := (hs.congr_of_eventuallyEq he).deriv
  rw [(Q.hasDerivAt t₀).deriv, hzero hnQ hzQ, hzero hnL hzL, hA₂, zero_mul, add_zero, zero_add] at h
  exact (mul_ne_zero hA' hW.ne') h.symm

/-- The two weak spectra cannot both vanish at a simple odd-axis pole
where their ordinary width is positive. -/
theorem upper_spectrum_pos_at_reference_middle {V L Q : ℝ[X]}
    {c₁ c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hcc₁ : c₁ < c₂) (hcc₂ : c₂ < c₃)
    (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t) (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hW : 0 < V.eval c₂) : 0 < Q.eval c₂ := by
  let A := referenceQuartic c₁ c₂ c₃
  have hA₂ : A.eval c₂ = 0 := by rw [referenceQuartic_eval, sub_self, mul_zero, zero_mul]
  have hA' : A.derivative.eval c₂ = c₂ * (-(c₁ - c₂) * (c₃ - c₂)) := by
    simp [A, referenceQuartic, sourceTriple, derivative_mul, derivative_sub]
  have hApos : 0 < A.derivative.eval c₂ := by
    rw [hA']
    exact mul_pos hc₂ (mul_pos (neg_pos.mpr (sub_neg.mpr hcc₁)) (sub_pos.mpr hcc₂))
  exact upper_spectrum_pos_at_simple_width_gate hc₂ hA₂ hApos.ne' hnL hnQ hdiff hW

/-- The root-exchange price is incompatible with two middle upper contacts
and three saturated lower contacts, with the last source root before the tail contact. -/
theorem projective_exclusion_of_corner_spectra (K : Box 7) {L Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v w f₁ f₂ z k : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzw : z < w) (hwC : w < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hk : 0 < k) (hQm : Q.Monic) (hQd : Q.natDegree = 7)
    (hLm : L.Monic) (hLd : L.natDegree = 7) (hL₀ : 0 < L.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hLa : L.eval a = 0) (hLb : L.eval b = 0) (hLw : L.eval w = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic c₁ c₂ c₃).eval t * (oddWidth K).eval t)
    (hW : ∀ t, 0 < t → 0 < (oddWidth K).eval t)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) : False := by
  let A := referenceQuartic c₁ c₂ c₃
  have ha := hr₁.trans hra
  have hab := haf₁.trans hf₁b
  have hb := ha.trans hab
  have hbu := hbc.trans hcu
  have huv := huf₂.trans hf₂v
  have hu := hb.trans hbu
  have hv := hu.trans huv
  have hvc := hvr₂.trans hrc₂
  have hvz := hvc.trans hcz
  have hz := hv.trans hvz
  have hAz : 0 < A.eval z := by
    rw [referenceQuartic_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hz (by linarith))
      (by linarith)) (by linarith)
  have hQb : Q.eval b = A.eval b * (oddWidth K).eval b := by rw [hdiff b hb.le, hLb, zero_add]
  have hex := twoExchange_price_of_corner_roots hr₁ hra haf₁ hf₁b hbc hcu huf₂ hf₂v hvr₂ hrc₂
    hcz (hzw.trans hwC) hcr₃ hrc₃ hk hQm hQd hQu hQv hQb hBQ
  obtain ⟨β, hβ, hLform⟩ := eightTail_three_contact_factor hLm hLd hL₀ hnL ha hab
    (hbu.trans (huv.trans (hvz.trans hzw))) hLa hLb hLw
  have hLfac (t : ℝ) : L.eval t = (t + -β) * (t - a)^2 * (t - b)^2 * (t - w)^2 := by
    simpa only [sub_eq_add_neg] using hLform t
  have hprice := oddWidth_projective_price_of_spectra ha hab hbc hcu huv hvc hcz hzw.le hwC
    (neg_pos.mpr hβ) hLfac hnQ hQu hQv hdiff hW
  have hwide : (oddWidth K).eval z ≤ Q.eval z / A.eval z := by
    rw [le_div_iff₀ hAz, hdiff z hz.le]
    change (oddWidth K).eval z * A.eval z ≤ L.eval z + A.eval z * (oddWidth K).eval z
    linarith only [hnL z hz.le]
  have hdiv := div_le_div_of_nonneg_right hwide
    (mul_nonneg (sub_nonneg.mpr (huv.trans hvz).le) (sub_nonneg.mpr hvz.le))
  have hbz := hbu.trans (huv.trans hvz)
  linarith only [hex, hprice, hdiv, hbz]

end

end SPR.N7
