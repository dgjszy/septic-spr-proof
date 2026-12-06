import SPR.N7.OddWidthHermite
import SPR.N7.TwoContactWidthBudget

/-!
# The early ordinary-width inequality of a saturated upper spectrum

A linear residual and three double contacts give the rational price
at the lower odd contacts. The two exact values and the first
derivative force the quadratic coefficient of the actual width to
exceed the second contact's normalized price.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The saturated upper spectrum divided by the reference odd-axis factor. -/
noncomputable def earlyContactRatio (c₁ c₂ c₃ u v w β t : ℝ) : ℝ :=
  (t + β) * (u - t) ^ 2 * (v - t) ^ 2 * (w - t) ^ 2 /
    (t * (c₁ - t) * (c₂ - t) * (c₃ - t))

/-- Upper price with an arbitrary final factor, used both for a real
double root and for the squared modulus of a conjugate pair. -/
noncomputable def factoredEarlyContactRatio (tail : ℝ → ℝ) (c₁ c₂ c₃ u v β t : ℝ) : ℝ :=
  (t + β) * (u - t) ^ 2 * (v - t) ^ 2 * tail t / (t * (c₁ - t) * (c₂ - t) * (c₃ - t))

private theorem normalized_deriv_mul {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : HasDerivAt f (f a * l) a) (hg : HasDerivAt g (g a * m) a) :
    HasDerivAt (fun t ↦ f t * g t) ((f a * g a) * (l + m)) a := by
  convert hf.mul hg using 1 <;> ring

private theorem normalized_deriv_div {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : HasDerivAt f (f a * l) a) (hg : HasDerivAt g (g a * m) a) (h : g a ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t) ((f a / g a) * (l - m)) a := by
  convert hf.div hg h using 1 <;> field_simp <;> ring

private theorem normalized_deriv_add (a β : ℝ) (h : a + β ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t + β) ((a + β) * (1 / (a + β))) a := by
  have h' : (a + β) * (1 / (a + β)) = 1 := by field_simp
  rw [h']
  exact (hasDerivAt_id a).add_const β

private theorem normalized_deriv_gap (a c : ℝ) (h : c - a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c - t) ((c - a) * (-1 / (c - a))) a := by
  have h' : (c - a) * (-1 / (c - a)) = -1 := by field_simp
  rw [h']
  exact (hasDerivAt_id a).const_sub c

private theorem normalized_deriv_gap_sq (a c : ℝ) (h : c - a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (c - t) ^ 2) ((c - a) ^ 2 * (-2 / (c - a))) a := by
  have hh := normalized_deriv_gap a c h
  convert normalized_deriv_mul hh hh using 1 <;> simp only [pow_two] <;> ring

private theorem factoredEarlyContactRatio_deriv {tail : ℝ → ℝ} {a c₁ c₂ c₃ u v β j : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hc₁ : a < c₁) (hc₂ : a < c₂) (hc₃ : a < c₃)
    (hu : a < u) (hv : a < v) (ht : HasDerivAt tail (tail a * (-2 * j)) a) :
    deriv (factoredEarlyContactRatio tail c₁ c₂ c₃ u v β) a = factoredEarlyContactRatio tail c₁ c₂ c₃ u v β a *
      ((1 / (c₁ - a) + 1 / (c₂ - a) + 1 / (c₃ - a)) -
        2 * (1 / (u - a) + 1 / (v - a) + j) - (1 / a - 1 / (a + β))) := by
  have h₀ : HasDerivAt (fun t : ℝ ↦ t) (a * (1 / a)) a := by
    simpa only [one_div, mul_inv_cancel₀ ha.ne'] using hasDerivAt_id a
  have hnum := normalized_deriv_mul
    (normalized_deriv_mul (normalized_deriv_mul
      (normalized_deriv_add a β (add_pos ha hβ).ne')
      (normalized_deriv_gap_sq a u (sub_pos.mpr hu).ne'))
      (normalized_deriv_gap_sq a v (sub_pos.mpr hv).ne'))
    ht
  have hden := normalized_deriv_mul
    (normalized_deriv_mul (normalized_deriv_mul h₀ (normalized_deriv_gap a c₁ (sub_pos.mpr hc₁).ne'))
      (normalized_deriv_gap a c₂ (sub_pos.mpr hc₂).ne'))
    (normalized_deriv_gap a c₃ (sub_pos.mpr hc₃).ne')
  have hden₀ : a * (c₁ - a) * (c₂ - a) * (c₃ - a) ≠ 0 :=
    (mul_pos (mul_pos (mul_pos ha (sub_pos.mpr hc₁)) (sub_pos.mpr hc₂)) (sub_pos.mpr hc₃)).ne'
  have h := (normalized_deriv_div hnum hden hden₀).deriv
  convert h using 1
  unfold factoredEarlyContactRatio
  ring

private theorem gap_ratio {a b c : ℝ} (h : a < c) :
    (c - b) / (c - a) = 1 - (b - a) / (c - a) := by
  field_simp [(sub_pos.mpr h).ne']
  ring

private theorem two_gap_product {a b u v : ℝ} (hab : a < b) (hu : b < u) (hv : b < v) :
    let y₁ := (b - a) / (u - a)
    let y₂ := (b - a) / (v - a)
    (1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (1 - (b - a) ^ 2 / ((u - b) * (v - b))) =
      (1 - (y₁ + y₂)) * (1 - y₁) * (1 - y₂) := by
  let y₁ := (b - a) / (u - a)
  let y₂ := (b - a) / (v - a)
  have hgu : (u - b) / (u - a) = 1 - y₁ := gap_ratio (hab.trans hu)
  have hgv : (v - b) / (v - a) = 1 - y₂ := gap_ratio (hab.trans hv)
  have hgu' : 0 < 1 - y₁ := hgu ▸ div_pos (sub_pos.mpr hu) (sub_pos.mpr (hab.trans hu))
  have hgv' : 0 < 1 - y₂ := hgv ▸ div_pos (sub_pos.mpr hv) (sub_pos.mpr (hab.trans hv))
  have hr : (b - a) ^ 2 / ((u - b) * (v - b)) = y₁ * y₂ / ((1 - y₁) * (1 - y₂)) := by
    rw [← hgu, ← hgv]
    dsimp only [y₁, y₂]
    have hn : (b - a) / (u - a) * ((b - a) / (v - a)) =
        (b - a) ^ 2 / ((u - a) * (v - a)) := by rw [pow_two, mul_div_mul_comm]
    have hd : (u - b) / (u - a) * ((v - b) / (v - a)) =
        ((u - b) * (v - b)) / ((u - a) * (v - a)) := by rw [mul_div_mul_comm]
    have hden := mul_ne_zero (sub_pos.mpr (hab.trans hu)).ne' (sub_pos.mpr (hab.trans hv)).ne'
    rw [hn, hd, div_div_div_comm, div_self hden, div_one]
  change (1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (1 - (b - a) ^ 2 / ((u - b) * (v - b))) = _
  rw [hr]
  field_simp [hgu'.ne', hgv'.ne']
  ring

private theorem width_hermite_of_ratio {V : ℝ[X]} {R : ℝ → ℝ} {a b g : ℝ}
    (hab : a < b) (hg : 0 < g) (hpos : 0 < R a) (hRa : R a = V.eval a)
    (hRb : R b = V.eval b) (hRd : deriv R a = V.derivative.eval a)
    (hcomp : 1 + (b - a) * deriv R a / R a < R b / R a * (1 - (b - a) ^ 2 / g)) :
    V.eval b / g < (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 := by
  have hmul := mul_lt_mul_of_pos_right hcomp hpos
  have hleft : (1 + (b - a) * deriv R a / R a) * R a = R a + (b - a) * deriv R a := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have hright : R b / R a * (1 - (b - a) ^ 2 / g) * R a =
      R b - (R b / g) * (b - a) ^ 2 := by
    field_simp [hpos.ne', hg.ne']
  rw [hleft, hright, hRa, hRb, hRd] at hmul
  apply (lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hab))).mpr
  linarith only [hmul]

/-- The early two-contact price is strictly below the second Hermite difference.
The tail factor has a nonpositive logarithmic derivative at the first node
and a ratio at the second node bounded below by the squared linear approximation. -/
theorem width_hermite_gt_factored_early_price {V : ℝ[X]} {tail : ℝ → ℝ}
    {a b c₁ c₂ c₃ u v β j : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u)
    (huv : u < v) (hvc : v < c₂) (hcc : c₂ < c₃) (hβ : 0 < β)
    (hpos : 0 < tail a) (hj : 0 ≤ j) (htail : HasDerivAt tail (tail a * (-2 * j)) a)
    (htailRatio : (1 - (b - a) * j) ^ 2 ≤ tail b / tail a)
    (hRa : factoredEarlyContactRatio tail c₁ c₂ c₃ u v β a = V.eval a)
    (hRb : factoredEarlyContactRatio tail c₁ c₂ c₃ u v β b = V.eval b)
    (hRd : deriv (factoredEarlyContactRatio tail c₁ c₂ c₃ u v β) a = V.derivative.eval a)
    (hd : 0 ≤ V.derivative.eval a) :
    V.eval b / ((u - b) * (v - b)) <
      (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 := by
  let R := factoredEarlyContactRatio tail c₁ c₂ c₃ u v β
  let Δ := b - a
  let x₁ := Δ / (c₁ - a)
  let x₂ := Δ / (c₂ - a)
  let x₃ := Δ / (c₃ - a)
  let y₁ := Δ / (u - a)
  let y₂ := Δ / (v - a)
  let y₃ := Δ * j
  let d := Δ / a
  let e := Δ / (a + β)
  let δ := d - e
  let l := Δ * deriv R a / R a
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hbu := hbc.trans hcu
  have hbv := hbu.trans huv
  have hbc₂ := hbv.trans hvc
  have hbc₃ := hbc₂.trans hcc
  have hca₁ := sub_pos.mpr (hab.trans hbc)
  have hca₂ := sub_pos.mpr (hab.trans hbc₂)
  have hca₃ := sub_pos.mpr (hab.trans hbc₃)
  have hua := sub_pos.mpr (hab.trans hbu)
  have hva := sub_pos.mpr (hab.trans hbv)
  have hRapos : 0 < R a := by dsimp [R, factoredEarlyContactRatio]; positivity
  have hl : 0 ≤ l := by
    dsimp only [l, R]
    rw [hRd]
    exact div_nonneg (mul_nonneg hΔ.le hd) hRapos.le
  have hδ : 0 < δ := by
    dsimp [δ, d, e]
    exact sub_pos.mpr (div_lt_div_of_pos_left hΔ ha (by linarith only [hβ]))
  have hsum : x₁ + x₂ + x₃ = 2 * (y₁ + y₂ + y₃) + δ + l := by
    have hd := factoredEarlyContactRatio_deriv ha hβ (hab.trans hbc) (hab.trans hbc₂) (hab.trans hbc₃)
      (hab.trans hbu) (hab.trans hbv) htail
    change deriv R a = R a * _ at hd
    dsimp only [l]
    rw [hd, mul_comm Δ, mul_assoc, mul_div_cancel_left₀ _ hRapos.ne']
    dsimp only [x₁, x₂, x₃, y₁, y₂, y₃, δ, d, e]
    ring
  have hratio := two_contact_budget_ratio
    (div_nonneg hΔ.le hca₂.le : 0 ≤ x₂) (div_nonneg hΔ.le hca₃.le : 0 ≤ x₃)
    (show x₁ < 1 from (div_lt_one hca₁).mpr (sub_lt_sub_right hbc _))
    (show x₂ ≤ y₂ from div_le_div_of_nonneg_left hΔ.le hva (sub_le_sub_right hvc.le _))
    (show x₃ ≤ y₂ from div_le_div_of_nonneg_left hΔ.le hva (sub_le_sub_right (hvc.trans hcc).le _))
    (show y₂ ≤ y₁ from div_le_div_of_nonneg_left hΔ.le hua (sub_le_sub_right huv.le _))
    (mul_nonneg hΔ.le hj : 0 ≤ y₃) hδ hl (div_nonneg hΔ.le (add_pos ha hβ).le : 0 ≤ e)
    (show d = e + δ by dsimp [δ]; ring) hsum
  have hfirst : (b + β) / (a + β) = 1 + e := by
    dsimp [e, Δ]
    field_simp [(add_pos ha hβ).ne']
    ring
  have hsecond : b / a = 1 + d := by
    dsimp [d, Δ]
    field_simp [ha.ne']
    ring
  have hRquot : R b / R a = (1 + e) / (1 + d) *
      (((1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (tail b / tail a)) /
        ((1 - x₁) * (1 - x₂) * (1 - x₃))) := by
    dsimp only [R, factoredEarlyContactRatio]
    rw [div_div_div_comm]
    simp only [mul_div_mul_comm, ← div_pow, hfirst, hsecond, gap_ratio (hab.trans hbc),
      gap_ratio (hab.trans hbc₂), gap_ratio (hab.trans hbc₃), gap_ratio (hab.trans hbu),
      gap_ratio (hab.trans hbv)]
    dsimp only [y₁, y₂, x₁, x₂, x₃, Δ]
    ring
  let g := (u - b) * (v - b)
  have hg : 0 < g := mul_pos (sub_pos.mpr hbu) (sub_pos.mpr hbv)
  let p := (1 - x₁) * (1 - x₂) * (1 - x₃)
  let q := (1 - (y₁ + y₂)) * (1 - y₁) * (1 - y₂)
  have hden : 0 < p := by
    apply mul_pos (mul_pos _ _) _
    · exact sub_pos.mpr ((div_lt_one hca₁).mpr (sub_lt_sub_right hbc _))
    · exact sub_pos.mpr ((div_lt_one hca₂).mpr (sub_lt_sub_right hbc₂ _))
    · exact sub_pos.mpr ((div_lt_one hca₃).mpr (sub_lt_sub_right hbc₃ _))
  have hY₁ : y₁ < 1 := (div_lt_one hua).mpr (sub_lt_sub_right hbu _)
  have hY₂ : y₂ < 1 := (div_lt_one hva).mpr (sub_lt_sub_right hbv _)
  have hY₁₂ : y₁ + y₂ < 1 := by
    have hx₁ : x₁ < 1 := (div_lt_one hca₁).mpr (sub_lt_sub_right hbc _)
    have hx₂ : x₂ ≤ y₂ := div_le_div_of_nonneg_left hΔ.le hva (sub_le_sub_right hvc.le _)
    have hx₃ : x₃ ≤ y₂ :=
      div_le_div_of_nonneg_left hΔ.le hva (sub_le_sub_right (hvc.trans hcc).le _)
    have hY₃ : 0 ≤ y₃ := mul_nonneg hΔ.le hj
    have hY₂le : y₂ ≤ y₁ :=
      div_le_div_of_nonneg_left hΔ.le hua (sub_le_sub_right huv.le _)
    linarith only [hsum, hx₁, hx₂, hx₃, hδ, hl, hY₃, hY₂le]
  have hnum : 0 < q := mul_pos (mul_pos (sub_pos.mpr hY₁₂) (sub_pos.mpr hY₁)) (sub_pos.mpr hY₂)
  have hd₀ : 0 < 1 + d := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hΔ.le ha.le)
  have he₀ : 0 < 1 + e :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hΔ.le (add_pos ha hβ).le)
  have hcomp : R b / R a * (1 - Δ ^ 2 / g) =
      (1 + e) / (1 + d) * ((q * (tail b / tail a)) / p) := by
    rw [hRquot]
    have hh := two_gap_product hab hbu hbv
    change (1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (1 - Δ ^ 2 / g) = q at hh
    calc
      _ = (1 + e) / (1 + d) *
          ((((1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (1 - Δ ^ 2 / g)) * (tail b / tail a)) / p) := by
        ring
      _ = _ := by rw [hh]
  have hcomparison : 1 + l < R b / R a * (1 - Δ ^ 2 / g) := by
    rw [hcomp]
    exact hratio.trans_le (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htailRatio hnum.le) hden.le)
      (div_pos he₀ hd₀).le)
  exact width_hermite_of_ratio hab hg hRapos hRa hRb hRd hcomparison

/-- Upper price for a two-pole reference and two double upper contacts. -/
noncomputable def twoPoleEarlyRatio (tail : ℝ → ℝ) (c₁ c₂ u v t : ℝ) : ℝ :=
  (u - t) ^ 2 * (v - t) ^ 2 * tail t / (t * (c₁ - t) * (c₂ - t))

private theorem twoPoleEarlyRatio_deriv {tail : ℝ → ℝ} {a c₁ c₂ u v j : ℝ}
    (ha : 0 < a) (hc₁ : a < c₁) (hc₂ : a < c₂) (hu : a < u) (hv : a < v)
    (ht : HasDerivAt tail (tail a * (-2 * j)) a) :
    deriv (twoPoleEarlyRatio tail c₁ c₂ u v) a = twoPoleEarlyRatio tail c₁ c₂ u v a *
      (1 / (c₁ - a) + 1 / (c₂ - a) - 2 * (1 / (u - a) + 1 / (v - a) + j) - 1 / a) := by
  have h₀ : HasDerivAt (fun t : ℝ ↦ t) (a * (1 / a)) a := by
    simpa only [one_div, mul_inv_cancel₀ ha.ne'] using hasDerivAt_id a
  have hnum := normalized_deriv_mul (normalized_deriv_mul
    (normalized_deriv_gap_sq a u (sub_pos.mpr hu).ne')
    (normalized_deriv_gap_sq a v (sub_pos.mpr hv).ne')) ht
  have hden := normalized_deriv_mul
    (normalized_deriv_mul h₀ (normalized_deriv_gap a c₁ (sub_pos.mpr hc₁).ne'))
    (normalized_deriv_gap a c₂ (sub_pos.mpr hc₂).ne')
  have hden₀ := (mul_pos (mul_pos ha (sub_pos.mpr hc₁)) (sub_pos.mpr hc₂)).ne'
  have h := (normalized_deriv_div hnum hden hden₀).deriv
  convert h using 1
  unfold twoPoleEarlyRatio
  ring

/-- On the one-end chart, a tail with nonpositive logarithmic derivative
and its squared tangent bound forces the strict early Hermite price. -/
theorem width_hermite_gt_twoPole_early_price {V : ℝ[X]} {tail : ℝ → ℝ}
    {a b c₁ c₂ u v j : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u)
    (huv : u < v) (hvc : v < c₂) (hpos : 0 < tail a) (hj : 0 ≤ j)
    (htail : HasDerivAt tail (tail a * (-2 * j)) a)
    (htailRatio : (1 - (b - a) * j) ^ 2 ≤ tail b / tail a)
    (hRa : twoPoleEarlyRatio tail c₁ c₂ u v a = V.eval a)
    (hRb : twoPoleEarlyRatio tail c₁ c₂ u v b = V.eval b)
    (hRd : deriv (twoPoleEarlyRatio tail c₁ c₂ u v) a = V.derivative.eval a)
    (hd : 0 ≤ V.derivative.eval a) :
    V.eval b / ((u - b) * (v - b)) <
      (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 := by
  let R := twoPoleEarlyRatio tail c₁ c₂ u v
  let Δ := b - a
  let x₁ := Δ / (c₁ - a)
  let x₂ := Δ / (c₂ - a)
  let y₁ := Δ / (u - a)
  let y₂ := Δ / (v - a)
  let y₃ := Δ * j
  let d := Δ / a
  let l := Δ * deriv R a / R a
  let g := (u - b) * (v - b)
  let p := (1 - x₁) * (1 - x₂)
  let q := (1 - (y₁ + y₂)) * (1 - y₁) * (1 - y₂)
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hbu := hbc.trans hcu
  have hbv := hbu.trans huv
  have hbc₂ := hbv.trans hvc
  have hca₁ := sub_pos.mpr (hab.trans hbc)
  have hca₂ := sub_pos.mpr (hab.trans hbc₂)
  have hua := sub_pos.mpr (hab.trans hbu)
  have hva := sub_pos.mpr (hab.trans hbv)
  have hRapos : 0 < R a := by dsimp [R, twoPoleEarlyRatio]; positivity
  have hl : 0 ≤ l := by
    dsimp only [l, R]
    rw [hRd]
    exact div_nonneg (mul_nonneg hΔ.le hd) hRapos.le
  have hdpos : 0 < d := div_pos hΔ ha
  have hsum : x₁ + x₂ = 2 * (y₁ + y₂ + y₃) + d + l := by
    have hd' := twoPoleEarlyRatio_deriv ha (hab.trans hbc) (hab.trans hbc₂)
      (hab.trans hbu) (hab.trans hbv) htail
    change deriv R a = R a * _ at hd'
    dsimp only [l]
    rw [hd', mul_comm Δ, mul_assoc, mul_div_cancel_left₀ _ hRapos.ne']
    dsimp only [x₁, x₂, y₁, y₂, y₃, d]
    ring
  have hx₁ : x₁ < 1 := (div_lt_one hca₁).mpr (sub_lt_sub_right hbc _)
  have hx₂ : x₂ ≤ y₂ := div_le_div_of_nonneg_left hΔ.le hva (sub_le_sub_right hvc.le _)
  have hy₂ : 0 ≤ y₂ := div_nonneg hΔ.le hva.le
  have hy₂₁ : y₂ ≤ y₁ := div_le_div_of_nonneg_left hΔ.le hua (sub_le_sub_right huv.le _)
  have hy₃ : 0 ≤ y₃ := mul_nonneg hΔ.le hj
  have hratio : 1 + l < (1 / (1 + d)) * (q * (1 - y₃)^2 / p) := by
    have h := two_contact_budget_ratio (x₃ := 0) (e := 0)
      (div_nonneg hΔ.le hca₂.le : 0 ≤ x₂) le_rfl hx₁ hx₂ hy₂ hy₂₁ hy₃ hdpos hl le_rfl
      (zero_add d).symm (by simpa only [add_zero] using hsum)
    simpa only [add_zero, sub_zero, mul_one, p, q] using h
  have hRquot : R b / R a = 1 / (1 + d) *
      (((1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (tail b / tail a)) / p) := by
    have hsecond : b / a = 1 + d := by
      dsimp [d, Δ]
      field_simp [ha.ne']
      ring
    calc
      R b / R a = ((1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (tail b / tail a)) / ((1 + d) * p) := by
        dsimp only [R, twoPoleEarlyRatio]
        rw [div_div_div_comm]
        simp only [mul_div_mul_comm, ← div_pow, hsecond, gap_ratio (hab.trans hbc),
          gap_ratio (hab.trans hbc₂), gap_ratio (hab.trans hbu), gap_ratio (hab.trans hbv),
          p, y₁, y₂, x₁, x₂, Δ, mul_assoc]
      _ = _ := by rw [one_div_mul_eq_div, div_div, mul_comm p]
  have hp : 0 < p := mul_pos (sub_pos.mpr hx₁)
    (sub_pos.mpr ((div_lt_one hca₂).mpr (sub_lt_sub_right hbc₂ _)))
  have hg : 0 < g := mul_pos (sub_pos.mpr hbu) (sub_pos.mpr hbv)
  have hY₁ : y₁ < 1 := (div_lt_one hua).mpr (sub_lt_sub_right hbu _)
  have hY₂ : y₂ < 1 := (div_lt_one hva).mpr (sub_lt_sub_right hbv _)
  have hY₁₂ : y₁ + y₂ < 1 := by linarith only [hsum, hx₁, hx₂, hdpos, hl, hy₃, hy₂₁]
  have hnum : 0 < q := mul_pos (mul_pos (sub_pos.mpr hY₁₂) (sub_pos.mpr hY₁)) (sub_pos.mpr hY₂)
  have hscaled : R b / R a * (1 - Δ ^ 2 / g) =
      1 / (1 + d) * (q * (tail b / tail a) / p) := by
    rw [hRquot]
    have hgap := two_gap_product hab hbu hbv
    change (1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (1 - Δ ^ 2 / g) = q at hgap
    rw [← hgap]
    ring
  apply width_hermite_of_ratio hab hg hRapos hRa hRb hRd
  change 1 + l < R b / R a * (1 - Δ ^ 2 / g)
  rw [hscaled]
  exact hratio.trans_le (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htailRatio hnum.le) hp.le)
    (one_div_nonneg.mpr (add_nonneg zero_le_one hdpos.le)))

/-- The early two-contact price for a third real double contact. -/
theorem width_hermite_gt_early_price {V : ℝ[X]} {a b c₁ c₂ c₃ u v w β : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u)
    (huv : u < v) (hvc : v < c₂) (hcc : c₂ < c₃) (hcw : c₃ < w) (hβ : 0 < β)
    (hRa : earlyContactRatio c₁ c₂ c₃ u v w β a = V.eval a)
    (hRb : earlyContactRatio c₁ c₂ c₃ u v w β b = V.eval b)
    (hRd : deriv (earlyContactRatio c₁ c₂ c₃ u v w β) a = V.derivative.eval a)
    (hd : 0 ≤ V.derivative.eval a) :
    V.eval b / ((u - b) * (v - b)) <
      (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 := by
  have haw := hab.trans (hbc.trans (hcu.trans (huv.trans (hvc.trans (hcc.trans hcw)))))
  have hwa := sub_pos.mpr haw
  have htail := normalized_deriv_gap_sq a w hwa.ne'
  have hratio : (1 - (b - a) * (1 / (w - a))) ^ 2 ≤ (w - b) ^ 2 / (w - a) ^ 2 := by
    rw [← div_pow, gap_ratio haw]
    simp only [mul_one_div]
    exact le_rfl
  exact width_hermite_gt_factored_early_price (tail := fun t ↦ (w - t) ^ 2) (j := 1 / (w - a))
    ha hab hbc hcu huv hvc hcc hβ (sq_pos_of_pos hwa)
    (one_div_nonneg.mpr hwa.le)
    (by simpa only [mul_one_div] using htail) hratio hRa hRb hRd hd

/-- For the original ordinary odd width the Hermite difference is its quadratic coefficient. -/
theorem oddWidth_quadratic_gt_early_price (K : Box 7) {a b c₁ c₂ c₃ u v w β : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u)
    (huv : u < v) (hvc : v < c₂) (hcc : c₂ < c₃) (hcw : c₃ < w) (hβ : 0 < β)
    (hRa : earlyContactRatio c₁ c₂ c₃ u v w β a = (oddWidth K).eval a)
    (hRb : earlyContactRatio c₁ c₂ c₃ u v w β b = (oddWidth K).eval b)
    (hRd : deriv (earlyContactRatio c₁ c₂ c₃ u v w β) a = (oddWidth K).derivative.eval a) :
    (oddWidth K).eval b / ((u - b) * (v - b)) < width K 5 := by
  have h := width_hermite_gt_early_price ha hab hbc hcu huv hvc hcc hcw hβ hRa hRb hRd
    (oddWidth_derivative_nonneg K ha.le)
  rwa [oddWidth_hermite_remainder, mul_div_cancel_right₀ _ (sq_pos_of_pos (sub_pos.mpr hab)).ne'] at h

end SPR.N7
