import SPR.N7.ProjectiveContactChart
import SPR.N7.ProjectiveCubicHermite

/-!
# Cubic physical widths in the projective contact chart

Homogenizing the true cubic width leaves one extra simple pole. Its
residue is bounded by the value of the same width at the late contact.
With this bound the two upper contacts enforce a strict price increase.
-/

namespace SPR.N7

open Polynomial
open scoped Topology

noncomputable section

/-- The affine constant of the cubic projective width, which may have either sign. -/
def cubicChartMiddle (V : ℝ[X]) (b w : ℝ) : ℝ :=
  2 * V.coeff 0 + (b + w) * V.coeff 1 + 2 * b * w * V.coeff 2 +
    V.coeff 3 * (3 * b * w ^ 2 - w ^ 3)

/-- The contribution of the original cubic coefficient to the additional pole. -/
def cubicChartResidue (V : ℝ[X]) (b w : ℝ) : ℝ := V.coeff 3 * (w - b) ^ 3

/-- The homogeneous width after division by the projective coordinate. -/
def cubicChartWidth (V : ℝ[X]) (b w : ℝ) : ℝ → ℝ :=
  projectiveCubicWidth (V.eval w) (cubicChartMiddle V b w) (V.eval b) (cubicChartResidue V b w)

/-- Exact homogenization of a cubic, including the residual pole at minus one. -/
theorem cubicChartWidth_mul_coordinate {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    {b w x : ℝ} (hx : 0 < x) : x * cubicChartWidth V b w x =
      (1 + x) ^ 2 * V.eval (contactChart b w x) := by
  rw [cubicChartWidth, projectiveCubicWidth, eval_width_degree_three hdeg w,
    eval_width_degree_three hdeg b, eval_width_degree_three hdeg (contactChart b w x)]
  unfold cubicChartMiddle cubicChartResidue contactChart
  field_simp [hx.ne', (add_pos zero_lt_one hx).ne']
  ring

private theorem chart_pos {b w x : ℝ} (hb : 0 < b) (hbw : b < w) (hx : 0 < x) :
    0 < contactChart b w x :=
  div_pos (add_pos hb (mul_pos (hb.trans hbw) hx)) (add_pos zero_lt_one hx)

private theorem chart_lt {b w x y : ℝ} (hbw : b < w) (hx : 0 < x) (hxy : x < y) :
    contactChart b w x < contactChart b w y := by
  unfold contactChart
  apply (div_lt_div_iff₀ (add_pos zero_lt_one hx) (add_pos zero_lt_one (hx.trans hxy))).mpr
  nlinarith only [mul_pos (sub_pos.mpr hbw) (sub_pos.mpr hxy)]

private theorem cubicWidth_eval_mono {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    (hV : ∀ j, 0 ≤ V.coeff j) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : V.eval x ≤ V.eval y := by
  rw [eval_width_degree_three hdeg x, eval_width_degree_three hdeg y]
  linarith only [mul_le_mul_of_nonneg_left hxy (hV 1),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (hV 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 3) (hV 3)]

private theorem cubicChartWidth_pos {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    (hW : ∀ t, 0 < t → 0 < V.eval t) {b w x : ℝ} (hb : 0 < b) (hbw : b < w) (hx : 0 < x) :
    0 < cubicChartWidth V b w x := by
  apply pos_of_mul_pos_right _ hx.le
  rw [cubicChartWidth_mul_coordinate hdeg hx]
  exact mul_pos (sq_pos_of_pos (add_pos zero_lt_one hx)) (hW _ (chart_pos hb hbw hx))

private theorem cubicChartWidth_mass_lt {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    (hV : ∀ j, 0 ≤ V.coeff j) (hW : ∀ t, 0 < t → 0 < V.eval t)
    {b w x y : ℝ} (hb : 0 < b) (hbw : b < w) (hx : 0 < x) (hxy : x < y) :
    x * cubicChartWidth V b w x < y * cubicChartWidth V b w y := by
  rw [cubicChartWidth_mul_coordinate hdeg hx, cubicChartWidth_mul_coordinate hdeg (hx.trans hxy)]
  have hp := chart_pos hb hbw hx
  have h₁ := pow_lt_pow_left₀ (by linarith only [hxy] : 1 + x < 1 + y)
    (add_pos zero_lt_one hx).le (by decide : 2 ≠ 0)
  have h₂ := cubicWidth_eval_mono hdeg hV hp.le (chart_lt hbw hx hxy).le
  exact (mul_lt_mul_of_pos_right h₁ (hW _ hp)).trans_le (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

private theorem cubicChartResidue_bounds {V : ℝ[X]} (hdeg : V.natDegree ≤ 3) (hV : ∀ j, 0 ≤ V.coeff j)
    {b w : ℝ} (hb : 0 ≤ b) (hbw : b < w) :
    0 ≤ cubicChartResidue V b w ∧ cubicChartResidue V b w ≤ V.eval w := by
  have hw := hb.trans_lt hbw
  have hgap := sub_pos.mpr hbw
  have hnonneg := mul_nonneg (hV 3) (pow_nonneg hgap.le 3)
  have hle := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hgap.le (sub_le_self w hb) 3) (hV 3)
  refine ⟨hnonneg, hle.trans ?_⟩
  rw [eval_width_degree_three hdeg w]
  linarith only [hV 0, mul_nonneg (hV 1) hw.le, mul_nonneg (hV 2) (sq_nonneg w)]

/-- A common concave parabola at the two projective nodes forces the true
cubic projective width to increase strictly across those nodes. -/
theorem cubicChartWidth_lt_of_quadratic_contacts {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    (hV : ∀ j, 0 ≤ V.coeff j) (hW : ∀ t, 0 < t → 0 < V.eval t)
    {b w u v p q k : ℝ} (hb : 0 < b) (hbw : b < w) (hu : 0 < u) (huv : u < v) (hk : 0 < k)
    {fs : List (ℝ × ℝ)} (hne : fs ≠ []) (hfs : ∀ e ∈ fs, 0 < e.1 ∧ e.1 < e.2)
    (hcontact : ∀ x ∈ ({u, v} : Set ℝ),
      let g := projectiveFactors fs (fun x ↦ x / cubicChartWidth V b w x)
      g x = k * (x - p) * (q - x) ∧ ∀ᶠ t in 𝓝 x, k * (t - p) * (q - t) ≤ g t) :
    cubicChartWidth V b w u < cubicChartWidth V b w v := by
  by_contra! hdec
  let g := cubicChartWidth V b w
  let f (x : ℝ) := x / g x
  have hg {x : ℝ} (hx : 0 < x) : 0 < g x := cubicChartWidth_pos hdeg hW hb hbw hx
  have hfd (x : ℝ) (hx : x ∈ ({u, v} : Set ℝ)) : DifferentiableAt ℝ f x := by
    have hx' : x = u ∨ x = v := by simpa using hx
    have hp : 0 < x := hx'.elim (fun he ↦ he ▸ hu) (fun he ↦ he ▸ hu.trans huv)
    exact (cubic_price_hasDerivAt hp (hg hp).ne').differentiableAt
  have hv := hu.trans huv
  obtain ⟨hJ₀, hJ⟩ := cubicChartResidue_bounds hdeg hV hb.le hbw
  obtain ⟨hpos, hel, hnonpos⟩ := projectiveCubicWidth_decrease_signs (hW b hb) hJ₀ hJ hu huv
    (hg hu) (hg hv) (cubicChartWidth_mass_lt hdeg hV hW hb hbw hu huv) hdec
  obtain ⟨hs, ht⟩ := projectiveFactors_hermite_of_quadratic_contacts hu huv hk hfd hfs hcontact
  exact hnonpos.not_gt (remove_projectiveFactors hfs hu huv (hfd u (by simp)) (hfd v (by simp))
    hpos hel hs ht hne)

private theorem cubicChartWidth_balance {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    (hW : ∀ t, 0 < t → 0 < V.eval t) {b w x : ℝ} (hb : 0 < b) (hbw : b < w) (hx : 0 < x) :
    V.eval (contactChart b w x) * (x / cubicChartWidth V b w x) = x ^ 2 / (1 + x) ^ 2 := by
  have hid := cubicChartWidth_mul_coordinate (V := V) (b := b) (w := w) hdeg hx
  have he : V.eval (contactChart b w x) = x * cubicChartWidth V b w x / (1 + x) ^ 2 := by
    rw [hid, mul_div_cancel_left₀ _ (sq_pos_of_pos (add_pos zero_lt_one hx)).ne']
  rw [he]
  field_simp [(cubicChartWidth_pos hdeg hW hb hbw hx).ne', (add_pos zero_lt_one hx).ne']

private theorem cubicChartWidth_at_original_node {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    {b w t : ℝ} (hbt : b < t) (htw : t < w) :
    cubicChartWidth V b w ((t - b) / (w - t)) =
      (w - b) ^ 2 * (V.eval t / ((t - b) * (w - t))) := by
  let x := (t - b) / (w - t)
  have hx : 0 < x := div_pos (sub_pos.mpr hbt) (sub_pos.mpr htw)
  have hid := cubicChartWidth_mul_coordinate (V := V) (b := b) (w := w) hdeg hx
  have hback : contactChart b w x = t := contactChart_at_coordinate (hbt.trans htw) htw
  rw [hback] at hid
  have he : cubicChartWidth V b w x = (1 + x) ^ 2 * V.eval t / x := by
    rw [← hid, mul_div_cancel_left₀ _ hx.ne']
  rw [he]
  dsimp only [x]
  field_simp [(sub_pos.mpr hbt).ne', (sub_pos.mpr htw).ne']
  ring

/-- The three lower contacts and the two upper contacts give the strict
comparison at the two original middle frequencies with the last contact as pole. -/
theorem cubicWidth_projective_price_of_spectra {V L Q : ℝ[X]}
    (hdeg : V.natDegree ≤ 3) (hV : ∀ j, 0 ≤ V.coeff j) (hW : ∀ t, 0 < t → 0 < V.eval t)
    {a b c₁ u v c₂ w c₃ β : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huv : u < v) (hvc : v < c₂) (hcw : c₂ < w) (hwc : w < c₃) (hβ : 0 < β)
    (hL : ∀ t, L.eval t = (t + β) * (t - a)^2 * (t - b)^2 * (t - w)^2)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (referenceQuartic c₁ c₂ c₃).eval t * V.eval t) :
    V.eval u / ((u - b) * (w - u)) < V.eval v / ((v - b) * (w - v)) := by
  have hb := ha.trans hab
  have hbu := hbc.trans hcu
  have hvw := hvc.trans hcw
  have hbw := hbu.trans (huv.trans hvw)
  obtain ⟨hU, hUJ, hfs, k, hk, hcont⟩ := contactChart_quadratic_contacts ha hab hbc hcu huv hvc hcw hwc
    hβ hL hnQ hQu hQv hdiff hW (fun _ hx ↦ cubicChartWidth_balance hdeg hW hb hbw hx)
  have hprice := cubicChartWidth_lt_of_quadratic_contacts hdeg hV hW hb hbw hU hUJ hk
    (by simp) hfs hcont
  rw [cubicChartWidth_at_original_node hdeg hbu (huv.trans hvw),
    cubicChartWidth_at_original_node hdeg (hbu.trans huv) hvw] at hprice
  exact lt_of_mul_lt_mul_left hprice (sq_nonneg _)

private theorem cubicWidth_price_difference {V : ℝ[X]} (hdeg : V.natDegree ≤ 3)
    {b u v z : ℝ} (hbu : b < u) (huv : u < v) (hvz : v < z) :
    V.eval z / ((z - u) * (z - v)) - V.eval b / ((u - b) * (v - b)) =
      (z - b) / (v - u) *
        (V.eval v / ((v - b) * (z - v)) - V.eval u / ((u - b) * (z - u))) +
      V.coeff 3 * (z - b) := by
  rw [eval_width_degree_three hdeg z, eval_width_degree_three hdeg b,
    eval_width_degree_three hdeg v, eval_width_degree_three hdeg u]
  field_simp [(sub_pos.mpr hbu).ne', (sub_pos.mpr (hbu.trans huv)).ne',
    (sub_pos.mpr hvz).ne', (sub_pos.mpr (huv.trans hvz)).ne', (sub_pos.mpr huv).ne']
  ring

/-- Move the pole comparison in the original frequency coordinate from
the last lower contact to the late source root, retaining the cubic contribution. -/
theorem cubicWidth_late_price_gt {V : ℝ[X]} (hdeg : V.natDegree ≤ 3) (h₃ : 0 ≤ V.coeff 3)
    {b u v z w : ℝ} (hbu : b < u) (huv : u < v) (hvz : v < z) (hzw : z ≤ w)
    (hVu : 0 ≤ V.eval u)
    (hprice : V.eval u / ((u - b) * (w - u)) < V.eval v / ((v - b) * (w - v))) :
    V.eval b / ((u - b) * (v - b)) < V.eval z / ((z - u) * (z - v)) := by
  let P := V.eval u / (u - b)
  let Q := V.eval v / (v - b)
  have hvw := hvz.trans_le hzw
  have huz := huv.trans hvz
  have huw := huv.trans hvw
  have hprice' : P / (w - u) < Q / (w - v) := by
    simpa only [P, Q, div_div] using hprice
  have hbuy : P * ((w - v) / (w - u)) < Q := by
    have h := (lt_div_iff₀ (sub_pos.mpr hvw)).mp hprice'
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using h
  have hratio : (z - v) / (z - u) ≤ (w - v) / (w - u) := by
    apply (div_le_div_iff₀ (sub_pos.mpr huz) (sub_pos.mpr huw)).mpr
    nlinarith only [mul_nonneg (sub_pos.mpr huv).le (sub_nonneg.mpr hzw)]
  have hnew : P / (z - u) < Q / (z - v) := by
    apply (lt_div_iff₀ (sub_pos.mpr hvz)).mpr
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hratio (div_nonneg hVu (sub_pos.mpr hbu).le)).trans_lt hbuy
  apply sub_pos.mp
  rw [cubicWidth_price_difference hdeg hbu huv hvz]
  have hbracket : 0 < V.eval v / ((v - b) * (z - v)) - V.eval u / ((u - b) * (z - u)) :=
    sub_pos.mpr (by simpa only [P, Q, div_div] using hnew)
  have hzb := sub_pos.mpr (hbu.trans huz)
  exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hzb (sub_pos.mpr huv)) hbracket)
    (mul_nonneg h₃ hzb.le)

/-- The cubic projective price contradicts the two-exchange price for two
unnormalized corner spectra when the last contact saturates the lower one. -/
theorem projective_exclusion_of_cubic_corner_spectra {V L Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v w f₁ f₂ z k : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzw : z < w) (hwC : w < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hk : 0 < k) (hQlead : 0 < Q.leadingCoeff) (hQd : Q.natDegree = 7)
    (hLlead : 0 < L.leadingCoeff) (hLd : L.natDegree = 7) (hL₀ : 0 < L.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hLa : L.eval a = 0) (hLb : L.eval b = 0) (hLw : L.eval w = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hVd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i) (hW : ∀ t, 0 < t → 0 < V.eval t)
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
  have hQb : Q.eval b = A.eval b * V.eval b := by rw [hdiff b hb.le, hLb, zero_add]
  have hex := twoExchange_price_of_unnormalized_corner_roots hr₁ hra haf₁ hf₁b hbc hcu huf₂ hf₂v
    hvr₂ hrc₂ hcz (hzw.trans hwC) hcr₃ hrc₃ hk hQlead hQd hQu hQv hQb hBQ
  let m := L.leadingCoeff⁻¹
  let scale (P : ℝ[X]) := C m * P
  have hm : 0 < m := inv_pos.mpr hLlead
  have hsx (P : ℝ[X]) (t : ℝ) : (scale P).eval t = m * P.eval t := by simp [scale]
  have hLm : (scale L).Monic := by
    change (C L.leadingCoeff⁻¹ * L).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hLlead.ne']
  have hLd' : (scale L).natDegree = 7 := (natDegree_C_mul hm.ne').trans hLd
  have hL₀' : 0 < (scale L).eval 0 := by rw [hsx]; exact mul_pos hm hL₀
  have hnL' (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (scale L).eval t := by rw [hsx]; exact mul_nonneg hm.le (hnL t ht)
  have hnQ' (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (scale Q).eval t := by rw [hsx]; exact mul_nonneg hm.le (hnQ t ht)
  obtain ⟨β, hβ, hLform⟩ := eightTail_three_contact_factor hLm hLd' hL₀' hnL' ha hab
    (hbu.trans (huv.trans (hvz.trans hzw))) (by rw [hsx, hLa, mul_zero]) (by rw [hsx, hLb, mul_zero])
    (by rw [hsx, hLw, mul_zero])
  have hLfac (t : ℝ) : (scale L).eval t = (t + -β) * (t - a)^2 * (t - b)^2 * (t - w)^2 := by
    simpa only [sub_eq_add_neg] using hLform t
  have hVd' : (scale V).natDegree ≤ 3 := (natDegree_C_mul_le m V).trans hVd
  have hV' (i : ℕ) : 0 ≤ (scale V).coeff i := by
    change 0 ≤ (C m * V).coeff i
    rw [coeff_C_mul]
    exact mul_nonneg hm.le (hV i)
  have hW' (t : ℝ) (ht : 0 < t) : 0 < (scale V).eval t := by rw [hsx]; exact mul_pos hm (hW t ht)
  have hdiff' (t : ℝ) (ht : 0 ≤ t) : (scale Q).eval t = (scale L).eval t + A.eval t * (scale V).eval t := by
    rw [hsx, hsx, hsx, hdiff t ht]
    ring
  have hp := cubicWidth_projective_price_of_spectra hVd' hV' hW' ha hab hbc hcu huv hvc
    (hcz.trans hzw) hwC (neg_pos.mpr hβ) hLfac hnQ' (by rw [hsx, hQu, mul_zero])
    (by rw [hsx, hQv, mul_zero]) hdiff'
  rw [hsx, hsx, mul_div_assoc, mul_div_assoc] at hp
  have hl := cubicWidth_late_price_gt hVd (hV 3) hbu huv hvz hzw.le (hW u hu).le
    (lt_of_mul_lt_mul_left hp hm.le)
  have hwide : V.eval z ≤ Q.eval z / A.eval z := by
    rw [le_div_iff₀ hAz, hdiff z hz.le]
    linarith only [hnL z hz.le]
  have hdiv := div_le_div_of_nonneg_right hwide
    (mul_nonneg (sub_nonneg.mpr (huv.trans hvz).le) (sub_nonneg.mpr hvz.le))
  have hbz := hbu.trans (huv.trans hvz)
  linarith only [hex, hl, hdiv, mul_pos hQlead (sub_pos.mpr hbz)]

end

end SPR.N7
