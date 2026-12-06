import SPR.N7.EarlyContactWidth
import SPR.N7.CubicWidthHermite
import SPR.N7.EightTailSaturation
import SPR.N7.TwoExchangePrice

/-!
# The spectral contradiction for two early and three upper contacts

The upper spectrum is saturated. The lower spectrum supplies the two
values and one derivative of the same ordinary odd width. At the last
source even root, weak nonnegativity forces a price in the opposite
direction from the two auxiliary root exchanges.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound Filter
open scoped Topology

noncomputable section

/-- The reference odd-axis cubic with the extra frequency factor. -/
def referenceQuartic (c₁ c₂ c₃ : ℝ) : ℝ[X] := X * sourceTriple c₁ c₂ c₃

theorem referenceQuartic_eval (c₁ c₂ c₃ t : ℝ) :
    (referenceQuartic c₁ c₂ c₃).eval t = t * (c₁ - t) * (c₂ - t) * (c₃ - t) := by
  rw [referenceQuartic, eval_mul, eval_X, sourceTriple_eval]
  ring

/-- The reference quartic has leading coefficient minus one. -/
theorem referenceQuartic_lc (c₁ c₂ c₃ : ℝ) :
    (referenceQuartic c₁ c₂ c₃).leadingCoeff = -1 := by
  rw [referenceQuartic, leadingCoeff_mul, leadingCoeff_X, sourceTriple_lc, one_mul]

/-- The roots of the reference quartic are the origin and the three odd roots. -/
theorem referenceQuartic_factors (c₁ c₂ c₃ : ℝ) :
    referenceQuartic c₁ c₂ c₃ = C (referenceQuartic c₁ c₂ c₃).leadingCoeff *
      nodeProduct (![0, c₁, c₂, c₃] : Fin 4 → ℝ) := by
  rw [referenceQuartic_lc, referenceQuartic, sourceTriple_factors, sourceTriple_lc,
    nodeProduct, nodeProduct, Fin.prod_univ_four, Fin.prod_univ_three]
  change X * (C (-1) * ((X - C c₁) * (X - C c₂) * (X - C c₃))) =
    C (-1) * ((X - C 0) * (X - C c₁) * (X - C c₂) * (X - C c₃))
  rw [map_zero, sub_zero]
  ring

/-- Two lower zeros give the width values and its left derivative wherever
the reference polynomial is positive in the first pole gap. -/
theorem width_contact_data_of_positive_reference {A V L Q : ℝ[X]} {R : ℝ → ℝ}
    {a b c₁ : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c₁)
    (hApos : ∀ {t : ℝ}, 0 < t → t < c₁ → 0 < A.eval t)
    (hR : R = fun t ↦ Q.eval t / A.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + A.eval t * V.eval t)
    (hL : ∀ t, 0 ≤ t → 0 ≤ L.eval t) (hLa : L.eval a = 0) (hLb : L.eval b = 0) :
    R a = V.eval a ∧ R b = V.eval b ∧ deriv R a = V.derivative.eval a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]
    change Q.eval a / A.eval a = _
    rw [hdiff a ha.le, hLa, zero_add, mul_div_cancel_left₀ _ (hApos ha (hab.trans hbc)).ne']
  · have hb := ha.trans hab
    rw [hR]
    change Q.eval b / A.eval b = _
    rw [hdiff b hb.le, hLb, zero_add, mul_div_cancel_left₀ _ (hApos hb hbc).ne']
  · have hmin : IsLocalMin (fun t ↦ L.eval t) a := by
      filter_upwards [Ioi_mem_nhds ha] with t ht
      rw [hLa]
      exact hL t ht.le
    have hda := hmin.hasDerivAt_eq_zero (L.hasDerivAt a)
    have hAane := (hApos ha (hab.trans hbc)).ne'
    have hz : HasDerivAt (fun t ↦ L.eval t / A.eval t) 0 a := by
      simpa only [hda, hLa, zero_mul, sub_zero, zero_div] using
        (L.hasDerivAt a).div (A.hasDerivAt a) hAane
    have hsum := hz.add (V.hasDerivAt a)
    rw [zero_add] at hsum
    apply HasDerivAt.deriv
    apply hsum.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha (hab.trans hbc)] with t ht
    rw [hR]
    change Q.eval t / A.eval t = L.eval t / A.eval t + V.eval t
    rw [hdiff t ht.1.le, add_div, mul_div_cancel_left₀ _ (hApos ht.1 ht.2).ne']

/-- Two positive lower zeros give the two early width values and the left
derivative of the upper ratio in the first gap of the four-pole reference. -/
theorem width_contact_data_from_spectra {V L Q : ℝ[X]} {R : ℝ → ℝ}
    {a b c₁ c₂ c₃ : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c₁)
    (hcc₁ : c₁ < c₂) (hcc₂ : c₂ < c₃)
    (hR : R = fun t ↦ Q.eval t / (referenceQuartic c₁ c₂ c₃).eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hL : ∀ t, 0 ≤ t → 0 ≤ L.eval t) (hLa : L.eval a = 0) (hLb : L.eval b = 0) :
    R a = V.eval a ∧ R b = V.eval b ∧ deriv R a = V.derivative.eval a := by
  apply width_contact_data_of_positive_reference ha hab hbc _ hR hdiff hL hLa hLb
  intro t ht htc
  rw [referenceQuartic_eval]
  exact mul_pos (mul_pos (mul_pos ht (sub_pos.mpr htc)) (sub_pos.mpr (htc.trans hcc₁)))
    (sub_pos.mpr (htc.trans (hcc₁.trans hcc₂)))

private theorem contact_data_from_spectra {V L Q : ℝ[X]}
    {a b c₁ c₂ c₃ u v w β : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c₁)
    (hcc₁ : c₁ < c₂) (hcc₂ : c₂ < c₃)
    (hQ : ∀ t, Q.eval t = (t + β) * (t - u)^2 * (t - v)^2 * (t - w)^2)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hL : ∀ t, 0 ≤ t → 0 ≤ L.eval t) (hLa : L.eval a = 0) (hLb : L.eval b = 0) :
    earlyContactRatio c₁ c₂ c₃ u v w β a = V.eval a ∧
      earlyContactRatio c₁ c₂ c₃ u v w β b = V.eval b ∧
      deriv (earlyContactRatio c₁ c₂ c₃ u v w β) a = V.derivative.eval a := by
  apply width_contact_data_from_spectra ha hab hbc hcc₁ hcc₂ ?_ hdiff hL hLa hLb
  funext t
  rw [hQ, referenceQuartic_eval]
  unfold earlyContactRatio
  ring

/-- The late quotient of the upper spectrum is at least the late ordinary-width
price wherever the upper and lower spectra differ by the odd width. -/
theorem oddWidth_late_price_le_spectrum (K : Box 7) {A L Q : ℝ[X]} {u v z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huz : u < z) (hvz : v < z)
    (hA : 0 < A.eval z) (hL : 0 ≤ L.eval z)
    (hQ : Q.eval z = L.eval z + A.eval z * (oddWidth K).eval z) :
    width K 5 ≤ (Q.eval z / A.eval z) / ((z - u) * (z - v)) := by
  apply (oddWidth_late_ratio_ge_quadratic K hu hv huz hvz).trans
  apply div_le_div_of_nonneg_right _ (mul_nonneg (sub_nonneg.mpr huz.le) (sub_nonneg.mpr hvz.le))
  rw [le_div_iff₀ hA, hQ]
  linarith only [hL]

/-- Strictly interlacing reference axes give positive residues at the four poles. -/
theorem reference_pole_residues_pos {c₁ c₂ c₃ r₁ r₂ r₃ k : ℝ}
    (hr₁ : 0 < r₁) (hrc₁ : r₁ < c₁) (hcr₂ : c₁ < r₂) (hrc₂ : r₂ < c₂)
    (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃) (hk : 0 < k) :
    ∀ i : Fin 4, 0 < residue (referenceQuartic c₁ c₂ c₃)
      (C k * sourceTriple r₁ r₂ r₃) (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i := by
  intro i
  unfold residue
  rw [eval_mul, eval_C, sourceTriple_eval]
  fin_cases i
  · change 0 < k * ((r₁ - 0) * (r₂ - 0) * (r₃ - 0)) /
      (referenceQuartic c₁ c₂ c₃).derivative.eval 0
    have hd : (referenceQuartic c₁ c₂ c₃).derivative.eval 0 = c₁ * c₂ * c₃ := by
      simp [referenceQuartic, derivative_mul, sourceTriple_eval]
    rw [hd]
    exact div_pos (mul_pos hk (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)))
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  · change 0 < k * ((r₁ - c₁) * (r₂ - c₁) * (r₃ - c₁)) /
      (referenceQuartic c₁ c₂ c₃).derivative.eval c₁
    have hd : (referenceQuartic c₁ c₂ c₃).derivative.eval c₁ =
        c₁ * (-(c₂ - c₁) * (c₃ - c₁)) := by
      simp [referenceQuartic, sourceTriple, derivative_mul, derivative_sub]
      all_goals ring
    rw [hd]
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (by linarith) (by linarith)) (by linarith)))
      (mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
  · change 0 < k * ((r₁ - c₂) * (r₂ - c₂) * (r₃ - c₂)) /
      (referenceQuartic c₁ c₂ c₃).derivative.eval c₂
    have hd : (referenceQuartic c₁ c₂ c₃).derivative.eval c₂ =
        c₂ * (-(c₁ - c₂) * (c₃ - c₂)) := by
      simp [referenceQuartic, sourceTriple, derivative_mul, derivative_sub]
      all_goals ring
    rw [hd]
    exact div_pos (mul_pos hk (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (by linarith))) (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
  · change 0 < k * ((r₁ - c₃) * (r₂ - c₃) * (r₃ - c₃)) /
      (referenceQuartic c₁ c₂ c₃).derivative.eval c₃
    have hd : (referenceQuartic c₁ c₂ c₃).derivative.eval c₃ =
        c₃ * (-(c₁ - c₃) * (c₂ - c₃)) := by
      simp [referenceQuartic, sourceTriple, derivative_mul, derivative_sub]
      all_goals ring
    rw [hd]
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (by linarith) (by linarith)) (by linarith)))
      (mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

/-- The common even root layout and original pole values give the auxiliary
price bound, regardless of which spectrum supplies the final saturated contact. -/
theorem twoExchange_price_of_corner_roots {Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v f₁ f₂ z k W : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzC : z < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hk : 0 < k) (hQm : Q.Monic) (hQd : Q.natDegree = 7)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hb₀ : Q.eval b = (referenceQuartic c₁ c₂ c₃).eval b * W)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) :
    z + (Q.eval z / (referenceQuartic c₁ c₂ c₃).eval z) / ((z - u) * (z - v)) <
      b + W / ((u - b) * (v - b)) := by
  let p : Fin 4 → ℝ := ![0, c₁, c₂, c₃]
  let B := C k * sourceTriple r₁ r₂ r₃
  have ha := hr₁.trans hra
  have hab := haf₁.trans hf₁b
  have hb := ha.trans hab
  have hc₁ := hb.trans hbc
  have huv := huf₂.trans hf₂v
  have hvc := hvr₂.trans hrc₂
  have hvz := hvc.trans hcz
  have hc₁₂ := (hcu.trans huv).trans hvc
  have hc₂₃ := hcz.trans hzC
  have hp : Function.Injective p := by
    apply (show StrictMono p from ?_).injective
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [p] at h ⊢ <;> linarith
  have hslot₁ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxc : x < c₁) (hyc : y < c₁)
      (i : Fin 4) : 0 < (x - p i) * (y - p i) := by
    fin_cases i <;> simp [p] <;>
      first | (apply mul_pos <;> linarith) | (apply mul_pos_of_neg_of_neg <;> linarith)
  have hslot₂ {x y : ℝ} (hx : c₁ < x) (hy : c₁ < y) (hxc : x < c₂) (hyc : y < c₂)
      (i : Fin 4) : 0 < (x - p i) * (y - p i) := by
    fin_cases i <;> simp [p] <;>
      first | (apply mul_pos <;> linarith) | (apply mul_pos_of_neg_of_neg <;> linarith)
  have hf₂₀ (i : Fin 4) : f₂ ≠ p i := by
    fin_cases i <;> simp [p] <;> intro h <;> linarith
  have hz₀ (i : Fin 4) : z ≠ p i := by
    fin_cases i <;> simp [p] <;> intro h <;> linarith
  have hBd : B.natDegree < 4 := by
    have htr := congrArg natDegree (sourceTriple_factors r₁ r₂ r₃)
    rw [natDegree_C_mul (by rw [sourceTriple_lc]; norm_num), nodeProduct_degree] at htr
    rw [show B = C k * sourceTriple r₁ r₂ r₃ from rfl, natDegree_C_mul hk.ne', htr]
    decide
  have hB₁ : B.eval r₁ = 0 := by simp [B, sourceTriple_eval]
  have hB₂ : B.eval r₂ = 0 := by simp [B, sourceTriple_eval]
  exact twoExchange_price_of_reference_zeros hp (referenceQuartic_lc c₁ c₂ c₃)
    (referenceQuartic_factors c₁ c₂ c₃) hBd hQm hQd (hra.trans hab) hf₁b
    ((hbc.trans hcu).trans (huv.trans hvr₂)) huf₂ (hbc.trans hcu) huv hvr₂ hvz hB₁ hB₂
    (hslot₁ hr₁ hb ((hra.trans hab).trans hbc) hbc)
    (hslot₁ (ha.trans haf₁) hb (hf₁b.trans hbc) hbc)
    (hslot₂ (hcu.trans huv) (hcu.trans (huv.trans hvr₂)) hvc hrc₂)
    (hslot₂ hcu (hcu.trans huv) (huv.trans hvc) hvc) hf₂₀ hz₀ hBQ
    (reference_pole_residues_pos hr₁ ((hra.trans hab).trans hbc) (hcu.trans (huv.trans hvr₂))
      hrc₂ hcr₃ hrc₃ hk) hb₀ hQu hQv

/-- The root-exchange price for a positive leading coefficient that need
not equal one. The leading coefficient pays for the gap `z - b`. -/
theorem twoExchange_price_of_unnormalized_corner_roots {Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v f₁ f₂ z k W : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzC : z < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hk : 0 < k) (hQlead : 0 < Q.leadingCoeff) (hQd : Q.natDegree = 7)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hb₀ : Q.eval b = (referenceQuartic c₁ c₂ c₃).eval b * W)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) :
    Q.leadingCoeff * (z - b) + (Q.eval z / (referenceQuartic c₁ c₂ c₃).eval z) /
      ((z - u) * (z - v)) < W / ((u - b) * (v - b)) := by
  let m := Q.leadingCoeff⁻¹
  let P := C m * Q
  have hm : 0 < m := inv_pos.mpr hQlead
  have hunit : m * Q.leadingCoeff = 1 := inv_mul_cancel₀ hQlead.ne'
  have hPm : P.Monic := by
    change (C m * Q).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, hunit]
  have hPd : P.natDegree = 7 := (natDegree_C_mul hm.ne').trans hQd
  have Peval (t : ℝ) : P.eval t = m * Q.eval t := by simp [P]
  have hbP : P.eval b = (referenceQuartic c₁ c₂ c₃).eval b * (m * W) := by
    rw [Peval, hb₀]
    ring
  have hpoles (i : Fin 4) : let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      P.eval p = (C (m * k) * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p := by
    dsimp only
    rw [Peval, hBQ i]
    simp only [eval_mul, eval_C]
    ring
  have hprice := twoExchange_price_of_corner_roots hr₁ hra haf₁ hf₁b hbc hcu huf₂ hf₂v hvr₂ hrc₂
    hcz hzC hcr₃ hrc₃ (mul_pos hm hk) hPm hPd (by rw [Peval, hQu, mul_zero])
    (by rw [Peval, hQv, mul_zero]) hbP hpoles
  rw [Peval, mul_div_assoc, mul_div_assoc, mul_div_assoc] at hprice
  apply lt_of_mul_lt_mul_left _ hm.le
  rw [mul_add, ← mul_assoc, hunit, one_mul]
  linarith only [hprice]

/-- Two lower contacts and three saturated upper contacts are impossible
when the even and odd root positions and pole values come from the same corner pair. -/
theorem twoExchange_exclusion_of_cubic_corner_spectra {V L Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v w f₁ f₂ z k : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzC : z < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hCw : c₃ < w) (hk : 0 < k) (hVd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i)
    (hQm : Q.Monic) (hQd : Q.natDegree = 7) (hQ₀ : 0 < Q.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) (hQw : Q.eval w = 0)
    (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) : False := by
  let A := referenceQuartic c₁ c₂ c₃
  have ha := hr₁.trans hra
  have hab := haf₁.trans hf₁b
  have hb := ha.trans hab
  have hu := (hb.trans hbc).trans hcu
  have huv := huf₂.trans hf₂v
  have hv := hu.trans huv
  have hvc := hvr₂.trans hrc₂
  have hvz := hvc.trans hcz
  have hc₁₂ := (hcu.trans huv).trans hvc
  have hc₂₃ := hcz.trans hzC
  have hb₀ : Q.eval b = A.eval b * V.eval b := by rw [hdiff b hb.le, hLb, zero_add]
  have hprice := twoExchange_price_of_corner_roots hr₁ hra haf₁ hf₁b hbc hcu huf₂ hf₂v hvr₂ hrc₂
    hcz hzC hcr₃ hrc₃ hk hQm hQd hQu hQv hb₀ hBQ
  obtain ⟨β, hβ, hQform⟩ := eightTail_three_contact_factor hQm hQd hQ₀ hnQ hu huv
    (hvz.trans (hzC.trans hCw)) hQu hQv hQw
  have hQform' (t : ℝ) : Q.eval t = (t + -β) * (t - u)^2 * (t - v)^2 * (t - w)^2 := by
    simpa only [sub_eq_add_neg] using hQform t
  obtain ⟨hRa, hRb, hRd⟩ := contact_data_from_spectra ha hab hbc hc₁₂ hc₂₃ hQform'
    hdiff hnL hLa hLb
  have h₁ := width_hermite_gt_early_price ha hab hbc hcu huv hvc hc₂₃ hCw
    (neg_pos.mpr hβ) hRa hRb hRd (cubicWidth_derivative_nonneg hVd hV ha.le)
  have hzpos := hv.trans hvz
  have hAz : 0 < A.eval z := by
    rw [referenceQuartic_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hzpos (by linarith))
      (by linarith)) (by linarith)
  have h₂ := cubicWidth_hermite_le_late_price hVd hV ha.le hab (hbc.trans hcu)
    ((hbc.trans hcu).trans huv) (huv.trans hvz) hvz
  have hupper : V.eval z ≤ Q.eval z / A.eval z := by
    rw [le_div_iff₀ hAz, hdiff z hzpos.le]
    linarith only [hnL z hzpos.le]
  have h₃ := div_le_div_of_nonneg_right hupper
    (mul_nonneg (sub_pos.mpr (huv.trans hvz)).le (sub_pos.mpr hvz).le)
  have hbz := (hbc.trans hcu).trans (huv.trans hvz)
  linarith only [hprice, h₁, h₂, h₃, hbz]

/-- A common positive rescaling of both spectra and their width allows the
upper spectrum to be normalized. Its leading coefficient may vary with the source. -/
theorem twoExchange_exclusion_of_unnormalized_spectra {V L Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v w f₁ f₂ z k : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzC : z < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hCw : c₃ < w) (hk : 0 < k) (hVd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i)
    (hQlead : 0 < Q.leadingCoeff) (hQd : Q.natDegree = 7) (hQ₀ : 0 < Q.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) (hQw : Q.eval w = 0)
    (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) : False := by
  let m := Q.leadingCoeff⁻¹
  let rescale (P : ℝ[X]) := C m * P
  have hm : 0 < m := inv_pos.mpr hQlead
  have heval (P : ℝ[X]) (t : ℝ) : (rescale P).eval t = m * P.eval t := by simp [rescale]
  have hQm : (rescale Q).Monic := by
    change (C Q.leadingCoeff⁻¹ * Q).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hQlead.ne']
  apply twoExchange_exclusion_of_cubic_corner_spectra (V := rescale V) (L := rescale L) (Q := rescale Q)
    hr₁ hra haf₁ hf₁b hbc hcu huf₂ hf₂v hvr₂ hrc₂ hcz hzC hcr₃ hrc₃ hCw (mul_pos hm hk)
    ((natDegree_C_mul_le m V).trans hVd) (fun i ↦ by
      change 0 ≤ (C m * V).coeff i
      rw [coeff_C_mul]
      exact mul_nonneg hm.le (hV i))
    hQm ((natDegree_C_mul hm.ne').trans hQd) (by rw [heval]; exact mul_pos hm hQ₀)
    (by rw [heval, hQu, mul_zero]) (by rw [heval, hQv, mul_zero]) (by rw [heval, hQw, mul_zero])
    (by rw [heval, hLa, mul_zero]) (by rw [heval, hLb, mul_zero])
    (fun t ht ↦ by rw [heval]; exact mul_nonneg hm.le (hnQ t ht))
    (fun t ht ↦ by rw [heval]; exact mul_nonneg hm.le (hnL t ht))
  · intro t ht
    rw [heval, heval, heval, hdiff t ht]
    ring
  · intro i
    dsimp only
    rw [heval, hBQ i]
    simp only [eval_mul, eval_C]
    ring

/-- The same comparison applies to the original monic corner pair and its quadratic odd width. -/
theorem twoExchange_exclusion_of_corner_spectra (K : Box 7) {L Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v w f₁ f₂ z k : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzC : z < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hCw : c₃ < w) (hk : 0 < k)
    (hQm : Q.Monic) (hQd : Q.natDegree = 7) (hQ₀ : 0 < Q.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) (hQw : Q.eval w = 0)
    (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t +
      (referenceQuartic c₁ c₂ c₃).eval t * (oddWidth K).eval t)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) : False := by
  exact twoExchange_exclusion_of_cubic_corner_spectra hr₁ hra haf₁ hf₁b hbc hcu huf₂ hf₂v hvr₂ hrc₂
    hcz hzC hcr₃ hrc₃ hCw hk ((oddWidth_degree K).trans (by decide)) (oddWidth_coeff_nonneg K)
    hQm hQd hQ₀ hQu hQv hQw hLa hLb hnQ hnL hdiff hBQ

end

end SPR.N7
