import SPR.N7.BalancedTailShape
import SPR.General.RadiusBound.PartialFractions

/-!
# The two late contacts of the balanced layout

A nonnegative polynomial addition to the ordinary even width reaches
the two existing middle gates. The resulting lower even polynomial has
the same positive constant, and factoring it at the gates relates the
two late contact values without requiring a new stable box.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

noncomputable section

private theorem affine_factor_cubic {P : ℝ[X]} (hdeg : P.natDegree ≤ 3)
    {k j : ℝ} (hkj : k < j) (hk : P.eval k = 0) (hj : P.eval j = 0) (h₀ : 0 < P.eval 0)
    (hk₀ : 0 < k) :
    ∃ q s : ℝ, 0 < q ∧ ∀ t, P.eval t = (q + s * t) * (t - k) * (t - j) := by
  obtain ⟨U, hU⟩ := dvd_iff_isRoot.mpr hk
  have hUj : U.eval j = 0 := by
    rw [hU, eval_mul, eval_sub, eval_X, eval_C] at hj
    exact (mul_eq_zero.mp hj).resolve_left (sub_pos.mpr hkj).ne'
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hUj
  have hR₀ : R ≠ 0 := by
    intro he
    simp [hU, hR, he] at h₀
  have hD : R.natDegree ≤ 1 := by
    rw [hU, hR, ← mul_assoc, natDegree_mul
      (mul_ne_zero (monic_X_sub_C k).ne_zero (monic_X_sub_C j).ne_zero) hR₀,
      (monic_X_sub_C k).natDegree_mul (monic_X_sub_C j), natDegree_X_sub_C, natDegree_X_sub_C] at hdeg
    omega
  have hRf : ∀ t, R.eval t = R.coeff 0 + R.coeff 1 * t := by
    intro t
    rw [eval_eq_sum_range' (n := 2) (by omega)]
    norm_num [Finset.sum_range_succ]
  have hform (t : ℝ) : P.eval t = (R.coeff 0 + R.coeff 1 * t) * (t - k) * (t - j) := by
    rw [hU, hR, eval_mul, eval_mul, hRf]
    simp only [eval_sub, eval_X, eval_C]
    ring
  refine ⟨R.coeff 0, R.coeff 1, ?_, hform⟩
  rw [hform, zero_sub, zero_sub, mul_zero, add_zero, mul_assoc, neg_mul_neg] at h₀
  exact pos_of_mul_pos_left h₀ (mul_nonneg hk₀.le (hk₀.trans hkj).le)

/-- Lower the even axis by a strictly positive amount at every positive
frequency so that it vanishes at both prescribed positive middle gates. -/
theorem balanced_pad_lower_even {D : ℝ[X]} (hdeg : D.natDegree ≤ 3) {k j : ℝ}
    (hk₀ : 0 < k) (hkj : k < j) (h₀ : 0 < D.eval 0) (hk : 0 < D.eval k) (hj : 0 < D.eval j) :
    ∃ q s : ℝ, 0 < q ∧ ∀ t, 0 < t → (q + s * t) * (t - k) * (t - j) < D.eval t := by
  let dk := D.eval k / (k * (j - k)^2)
  let dj := D.eval j / (j * (j - k)^2)
  let pad := C dk * (X - C j)^2 + C dj * (X - C k)^2
  let P := D - X * pad
  have hdjk := sq_pos_of_pos (sub_pos.mpr hkj)
  have hj₀ := hk₀.trans hkj
  have hdk := div_pos hk (mul_pos hk₀ hdjk)
  have hdj := div_pos hj (mul_pos hj₀ hdjk)
  have hPdeg : P.natDegree ≤ 3 := by
    apply (natDegree_sub_le D _).trans (max_le hdeg ?_)
    dsimp only [pad]
    compute_degree
  have hPe (t : ℝ) : P.eval t = D.eval t - t * (dk * (t - j)^2 + dj * (t - k)^2) := by
    simp [P, pad]
  have hPk : P.eval k = 0 := by
    rw [hPe, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    dsimp only [dk]
    rw [show (k - j)^2 = (j - k)^2 by ring]
    field_simp [hk₀.ne', (sub_pos.mpr hkj).ne']
    simp
  have hPj : P.eval j = 0 := by
    rw [hPe, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    dsimp only [dj]
    field_simp [hj₀.ne', (sub_pos.mpr hkj).ne']
    simp
  have hP₀ : 0 < P.eval 0 := by rw [hPe, zero_mul, sub_zero]; exact h₀
  obtain ⟨q, s, hq, heval⟩ := affine_factor_cubic hPdeg hkj hPk hPj hP₀ hk₀
  refine ⟨q, s, hq, ?_⟩
  intro t ht
  rw [← heval, hPe]
  have hs : 0 < dk * (t - j)^2 + dj * (t - k)^2 := by
    by_cases he : t = j
    · rw [he, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
      exact mul_pos hdj hdjk
    · exact add_pos_of_pos_of_nonneg (mul_pos hdk (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))
        (mul_nonneg hdj.le (sq_nonneg _))
  exact sub_lt_self _ (mul_pos ht hs)

/-- The square correction turns the two late corner contacts into a strict
comparison of the tail quotients. A remaining reference factor can be kept
in the quotient or omitted when the reference has one fewer pole. -/
theorem tail_contact_price_rises {D : ℝ[X]} {φ : ℝ → ℝ}
    {r₁ r₂ r₃ c₁ p i k h j e f B₀ S₀ : ℝ}
    (hr₁ : r₁ < c₁) (hr₁i : r₁ < i) (hc₁ : c₁ < r₂) (hi : i < r₂)
    (hr₂₀ : 0 < r₂) (hre : r₂ < e) (hek : e < k) (hkf : k < f) (hfp : f < p)
    (hpj : p < j) (hjr : j < r₃) (hrh : r₃ < h)
    (hB₀ : 0 < B₀) (hS₀ : 0 < S₀) (hDdeg : D.natDegree ≤ 3)
    (hD₀ : 0 < D.eval 0) (hDk : 0 < D.eval k) (hDj : 0 < D.eval j)
    (hzero : ∀ t ∈ ({e, f} : Set ℝ),
      B₀ * ((t - r₁) * (t - r₂) * (r₃ - t)) * D.eval t -
        t * (t - c₁) * (p - t) * φ t *
          (S₀ * ((t - i) * (t - k) * (h - t))) = 0) :
    let G (t : ℝ) := (t - c₁) * (t - i) * φ t / ((t - r₁) * (t - r₂) * (r₃ - t))
    let ξ (t : ℝ) := (S₀ / B₀) * (h - t) * ((p - t) / (j - t))
    0 < ξ e ∧ ξ f ≤ ξ e ∧ G e * ξ e < G f * ξ f := by
  have hkj := hkf.trans (hfp.trans hpj)
  have hk₀ := hr₂₀.trans (hre.trans hek)
  have hef := hek.trans hkf
  have he₀ := hr₂₀.trans hre
  have hf₀ := he₀.trans hef
  obtain ⟨q, s, hq, hD⟩ := balanced_pad_lower_even hDdeg hk₀ hkj hD₀ hDk hDj
  let G (t : ℝ) := (t - c₁) * (t - i) * φ t / ((t - r₁) * (t - r₂) * (r₃ - t))
  let ξ (t : ℝ) := (S₀ / B₀) * (h - t) * ((p - t) / (j - t))
  let den (t : ℝ) := (t - r₁) * (t - r₂) * (r₃ - t)
  have hpay (t : ℝ) (ht : t ∈ ({e, f} : Set ℝ)) :
      t * B₀ * den t * ((t - k) * (t - j)) * (q / t + s + G t * ξ t) < 0 := by
    have hh : t = e ∨ t = f := by simpa using ht
    have hte : e ≤ t := hh.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ hef.le)
    have htf : t ≤ f := hh.elim (fun h ↦ h ▸ hef.le) (fun h ↦ h ▸ le_rfl)
    have ht₀ := he₀.trans_le hte
    have ht₁ := (hr₁.trans (hc₁.trans hre)).trans_le hte
    have ht₂ := hre.trans_le hte
    have htj := htf.trans_lt (hfp.trans hpj)
    have ht₃ := htj.trans hjr
    have hden : 0 < den t := mul_pos (mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr ht₂)) (sub_pos.mpr ht₃)
    have heval : t * B₀ * den t * ((t - k) * (t - j)) * (q / t + s + G t * ξ t) =
        B₀ * den t * ((q + s * t) * (t - k) * (t - j)) -
          t * (t - c₁) * (p - t) * φ t * (S₀ * ((t - i) * (t - k) * (h - t))) := by
      dsimp only [G, ξ, den]
      field_simp [hB₀.ne', ht₀.ne', (sub_pos.mpr ht₁).ne', (sub_pos.mpr ht₂).ne',
        (sub_pos.mpr ht₃).ne', (sub_pos.mpr htj).ne']
      ring
    rw [heval]
    have hg := mul_lt_mul_of_pos_left (hD t ht₀) (mul_pos hB₀ hden)
    exact (sub_lt_sub_right hg _).trans_eq (hzero t ht)
  have hleft := hpay e (by simp)
  have hright := hpay f (by simp)
  have hdene : 0 < den e :=
    mul_pos (mul_pos (sub_pos.mpr (hr₁.trans (hc₁.trans hre))) (sub_pos.mpr hre))
      (sub_pos.mpr (hef.trans (hfp.trans (hpj.trans hjr))))
  have hdenf : 0 < den f :=
    mul_pos (mul_pos (sub_pos.mpr (hr₁.trans (hc₁.trans (hre.trans hef))))
      (sub_pos.mpr (hre.trans hef))) (sub_pos.mpr (hfp.trans (hpj.trans hjr)))
  have hepay := Left.neg_of_mul_neg_right hleft
    (mul_nonneg (mul_nonneg (mul_nonneg he₀.le hB₀.le) hdene.le)
      (mul_pos_of_neg_of_neg (sub_neg.mpr hek) (sub_neg.mpr (hek.trans hkj))).le)
  have hneg : f * B₀ * den f * ((f - k) * (f - j)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos hf₀ hB₀) hdenf)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hkf) (sub_neg.mpr (hfp.trans hpj)))
  have hfpay := pos_of_mul_neg_right hright hneg.le
  have hqfall := div_lt_div_of_pos_left hq he₀ hef
  have hu : G e * ξ e < G f * ξ f := by linarith only [hepay, hfpay, hqfall]
  have hξe : 0 < ξ e := mul_pos (mul_pos (div_pos hS₀ hB₀)
    (sub_pos.mpr (hef.trans (hfp.trans (hpj.trans (hjr.trans hrh))))))
    (div_pos (sub_pos.mpr (hef.trans hfp)) (sub_pos.mpr (hef.trans (hfp.trans hpj))))
  have hratio : (p - f) / (j - f) ≤ (p - e) / (j - e) := by
    apply (div_le_div_iff₀ (sub_pos.mpr (hfp.trans hpj)) (sub_pos.mpr (hef.trans (hfp.trans hpj)))).mpr
    nlinarith only [mul_nonneg (sub_pos.mpr hef).le (sub_pos.mpr hpj).le]
  have hξ : ξ f ≤ ξ e := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left hef.le _) (div_pos hS₀ hB₀).le)
      hratio (div_pos (sub_pos.mpr hfp) (sub_pos.mpr (hfp.trans hpj))).le
      (mul_nonneg (div_pos hS₀ hB₀).le (sub_pos.mpr (hef.trans (hfp.trans (hpj.trans (hjr.trans hrh))))).le)
  exact ⟨hξe, hξ, hu⟩

/-- The two actual late upper-odd contacts force the balanced rational
factor to rise between the upper middle pole and the second reference pole. -/
theorem balanced_tail_shape_rises_of_late_contacts {D : ℝ[X]}
    {r₁ r₂ r₃ c₁ p c₃ i k h j e f B₀ S₀ : ℝ}
    (hr₁ : r₁ < c₁) (hr₁i : r₁ < i) (hc₁ : c₁ < r₂) (hi : i < r₂)
    (hr₂₀ : 0 < r₂) (hre : r₂ < e) (hek : e < k) (hkf : k < f) (hfp : f < p)
    (hpj : p < j) (hjr : j < r₃) (hrc : r₃ < c₃) (hrh : r₃ < h)
    (hB₀ : 0 < B₀) (hS₀ : 0 < S₀) (hDdeg : D.natDegree ≤ 3)
    (hD₀ : 0 < D.eval 0) (hDk : 0 < D.eval k) (hDj : 0 < D.eval j)
    (hzero : ∀ t ∈ ({e, f} : Set ℝ),
      B₀ * ((t - r₁) * (t - r₂) * (r₃ - t)) * D.eval t -
        t * (t - c₁) * (p - t) * (c₃ - t) *
          (S₀ * ((t - i) * (t - k) * (h - t))) = 0) :
    balancedTailShape r₁ r₂ r₃ c₁ i c₃ k < balancedTailShape r₁ r₂ r₃ c₁ i c₃ p := by
  obtain ⟨hξe, hξ, hu⟩ := tail_contact_price_rises (φ := fun t ↦ c₃ - t)
    hr₁ hr₁i hc₁ hi hr₂₀ hre hek hkf hfp hpj hjr hrh hB₀ hS₀ hDdeg hD₀ hDk hDj hzero
  exact balancedTailShape_rises_of_two_contacts hr₁ hr₁i hc₁ hi hre hek hkf hfp
    (hpj.trans hjr) hrc hξe hξ hu

/-- The late corner comparison for a reference odd axis with two positive roots. -/
theorem twoPole_tail_shape_rises_of_late_contacts {D : ℝ[X]}
    {r₁ r₂ r₃ c₁ p i k h j e f B₀ S₀ : ℝ}
    (hr₁ : r₁ < c₁) (hr₁i : r₁ < i) (hc₁ : c₁ < r₂) (hi : i < r₂)
    (hr₂₀ : 0 < r₂) (hre : r₂ < e) (hek : e < k) (hkf : k < f) (hfp : f < p)
    (hpj : p < j) (hjr : j < r₃) (hrh : r₃ < h)
    (hB₀ : 0 < B₀) (hS₀ : 0 < S₀) (hDdeg : D.natDegree ≤ 3)
    (hD₀ : 0 < D.eval 0) (hDk : 0 < D.eval k) (hDj : 0 < D.eval j)
    (hzero : ∀ t ∈ ({e, f} : Set ℝ),
      B₀ * ((t - r₁) * (t - r₂) * (r₃ - t)) * D.eval t -
        t * (t - c₁) * (p - t) * (S₀ * ((t - i) * (t - k) * (h - t))) = 0) :
    twoPoleTailShape r₁ r₂ r₃ c₁ i k < twoPoleTailShape r₁ r₂ r₃ c₁ i p := by
  obtain ⟨hξe, hξ, hu⟩ := tail_contact_price_rises (φ := fun _ ↦ 1)
    hr₁ hr₁i hc₁ hi hr₂₀ hre hek hkf hfp hpj hjr hrh hB₀ hS₀ hDdeg hD₀ hDk hDj
    (by simpa only [mul_one] using hzero)
  exact twoPoleTailShape_rises_of_two_contacts hr₁ hr₁i hc₁ hi hre hek hkf hfp
    (hpj.trans hjr) hξe hξ (by simpa only [twoPoleTailShape, mul_one] using hu)

end

end SPR.N7
