import SPR.N7.SinglePoleBaseline
import SPR.N7.SinglePoleThreshold

/-!
# Ordering the three ratios in the normalized single-pole spectrum

Both residual chords are evaluated at the same three poles.
Their exact spectral equality and the strict mixed price order
the last ratio between the two early ratios.
-/

namespace SPR.N7

open Polynomial

/-- A nonnegative quadratic on the positive axis satisfies
the three-node square-root chord bound. -/
theorem singlePole_eval_quadratic_chord {P : ℝ[X]} (hP : P.natDegree ≤ 2)
    (hn : ∀ t ≥ 0, 0 ≤ P.eval t) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    u * Real.sqrt (P.eval v) ≤ (v - u) * Real.sqrt (P.eval 0) + v * Real.sqrt (P.eval u) := by
  have hq (t : ℝ) : P.eval t = P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 := by
    rw [eval_eq_sum_range' (show P.natDegree < 3 by omega)]
    simp [Finset.sum_range_succ]
    ring
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 :=
    hq t ▸ hn t ht
  have hc := sqrt_quadratic_halfAxis_chord hnonneg hu huv
  have hz : P.eval 0 = P.coeff 0 := by rw [hq]; ring
  rw [hq, hz, hq]
  exact hc

/-- The two quadratic chords order the three ratios and force
strict growth of the lower residual's scaled amplitude. -/
theorem singlePole_contact_ratio_growth {u l m v : ℝ} {H I U : ℝ[X]}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2)
    (hHn : ∀ t, 0 ≤ H.eval t) (hIn : ∀ t ≥ 0, 0 ≤ I.eval t)
    (hS : (1 - X) ^ 2 * H + X * ((X - C u) * (X - C v)) * U =
      ((X - C l) * (X - C m)) ^ 2 * I)
    (hPrice : let Z (t : ℝ) := singlePoleRatio l m 1 t * H.eval t
      (v - u) * Real.sqrt (Z 0) + v * Real.sqrt (Z u) < u * Real.sqrt (Z v)) :
    let K := singlePoleContactRatio l m
    0 < K v ∧ K v < K 0 ∧ K u < K v ∧
      v * Real.sqrt (H.eval u) < u * Real.sqrt (H.eval v) := by
  let K := singlePoleContactRatio l m
  let R := singlePoleRatio l m 1
  have huv := hul.trans (hlm.trans hmv)
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hv₀ := hu.trans huv
  have hβ := sub_pos.mpr (huv.trans hv)
  have hd := sub_pos.mpr hv
  have hG₀ : 0 < ((0 - l) * (0 - m)) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm)
  have hG₁ : 0 < ((u - l) * (u - m)) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hul) (sub_neg.mpr (hul.trans hlm))
  have hG₂ : 0 < ((v - l) * (v - m)) :=
    mul_pos (sub_pos.mpr (hlm.trans hmv)) (sub_pos.mpr hmv)
  have hR₀ : 0 < R 0 := div_pos (by norm_num) hG₀
  have hR₁ : 0 < R u := div_pos hβ hG₁
  have hR₂ : 0 < R v := div_pos hd hG₂
  have hR₀₁ : R 0 < R u := by
    have hf (t : ℝ) : R t = ((1 - t) / (l - t)) * (1 / (m - t)) := by
      unfold R singlePoleRatio
      rw [div_mul_div_comm]
      congr 1 <;> ring
    have hFirst : 1 / l < (1 - u) / (l - u) := by
      apply (div_lt_div_iff₀ hl (sub_pos.mpr hul)).mpr
      have hprod := mul_pos hu (sub_pos.mpr (hlm.trans (hmv.trans hv)))
      nlinarith only [hprod]
    have hSecond := one_div_lt_one_div_of_lt (sub_pos.mpr (hul.trans hlm))
      (show m - u < m by linarith only [hu])
    rw [hf 0, hf u]
    simp only [sub_zero]
    exact (mul_lt_mul_of_pos_right hFirst (one_div_pos.mpr hm)).trans
      (mul_lt_mul_of_pos_left hSecond (div_pos hβ (sub_pos.mpr hul)))
  have hspec (t : ℝ) (ht : t = 0 ∨ t = u ∨ t = v)
      (hG : (t - l) * (t - m) ≠ 0) : I.eval t = R t ^ 2 * H.eval t := by
    have hs := congrArg (eval t) hS
    change ((1 - X) ^ 2 * H + X * ((X - C u) * (X - C v)) * U).eval t =
      (((X - C l) * (X - C m)) ^ 2 * I).eval t at hs
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C] at hs
    have hz : t * ((t - u) * (t - v)) = 0 := by
      rcases ht with rfl | rfl | rfl <;> simp
    rw [hz, zero_mul, add_zero] at hs
    unfold R singlePoleRatio
    rw [div_pow, div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero _ hG)).mpr
    linarith only [hs]
  have hsqrtI (t : ℝ) (ht : t = 0 ∨ t = u ∨ t = v)
      (hG : (t - l) * (t - m) ≠ 0) (hR : 0 ≤ R t) :
      Real.sqrt (I.eval t) = R t * Real.sqrt (H.eval t) := by
    rw [hspec t ht hG, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR]
  have hHc := singlePole_eval_quadratic_chord hH (fun t _ ↦ hHn t) hu huv
  have hIc := singlePole_eval_quadratic_chord hI hIn hu huv
  change u * Real.sqrt (I.eval v) ≤
    (v - u) * Real.sqrt (I.eval 0) + v * Real.sqrt (I.eval u) at hIc
  rw [hsqrtI _ (Or.inl rfl) hG₀.ne' hR₀.le, hsqrtI _ (Or.inr (Or.inl rfl)) hG₁.ne' hR₁.le,
    hsqrtI _ (Or.inr (Or.inr rfl)) hG₂.ne' hR₂.le] at hIc
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hs₂ := Real.sqrt_pos.mpr hR₂
  have hrs := Real.sqrt_lt_sqrt hR₀.le hR₀₁
  have hp := hPrice
  change (v - u) * Real.sqrt (R 0 * H.eval 0) + v * Real.sqrt (R u * H.eval u) <
    u * Real.sqrt (R v * H.eval v) at hp
  rw [Real.sqrt_mul hR₀.le, Real.sqrt_mul hR₁.le, Real.sqrt_mul hR₂.le] at hp
  rw [← Real.sq_sqrt hR₀.le, ← Real.sq_sqrt hR₁.le, ← Real.sq_sqrt hR₂.le] at hIc
  obtain ⟨hr₀₂, hr₂₁, hgrowth⟩ := fourHeight_price_order hu huv hs₀ hrs hs₂
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hHc hIc hp
  have hR₀₂ := (Real.sqrt_lt_sqrt_iff hR₀.le).mp hr₀₂
  have hR₂₁ := (Real.sqrt_lt_sqrt_iff hR₂.le).mp hr₂₁
  have hrec (t : ℝ) : K t = 1 / R t := by
    unfold K R singlePoleContactRatio singlePoleRatio
    rw [one_div, inv_div]
  change 0 < K v ∧ K v < K 0 ∧ K u < K v ∧
    v * Real.sqrt (H.eval u) < u * Real.sqrt (H.eval v)
  rw [hrec v, hrec 0, hrec u]
  exact ⟨one_div_pos.mpr hR₂, one_div_lt_one_div_of_lt hR₀ hR₀₂,
    one_div_lt_one_div_of_lt hR₂ hR₂₁, hgrowth⟩


/-- The contact-ratio order on the given normalized baseline. -/
theorem SinglePoleBaseline.contact_ratio_order (E : SinglePoleBaseline) :
    let K := singlePoleContactRatio E.l E.m
    0 < K E.v ∧ K E.v < K 0 ∧ K E.u < K E.v := by
  obtain ⟨h₀, h₁, h₂, _⟩ := singlePole_contact_ratio_growth E.u_pos E.u_l E.l_m E.m_v E.v_one
    E.H_degree E.I_degree E.H_nonneg E.I_nonneg E.spectrum E.strict_price
  exact ⟨h₀, h₁, h₂⟩

end SPR.N7
