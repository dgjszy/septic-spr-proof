import SPR.N7.BalancedResidual
import SPR.N7.TwoPoleEndpointPrice

/-!
# The one-end residual after the two upper contacts

The upper spectrum can have degree below six. A residual of degree at
most one is nondecreasing, while a quadratic with its center at or
beyond the early contact contradicts the strict exchange price.
-/

namespace SPR.N7

open Polynomial Filter Set

private theorem residual_leadingCoeff_nonneg {H : ℝ[X]} (hd : 0 < H.natDegree)
    (hn : ∀ t, 0 ≤ t → 0 ≤ H.eval t) : 0 ≤ H.leadingCoeff := by
  by_contra! hneg
  have hl := H.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.mp hd) hneg.le
  obtain ⟨t, ht, hval⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hl.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  exact (hn t ht.le).not_gt hval

private theorem residual_eval_quadratic {H : ℝ[X]} (hd : H.natDegree ≤ 2) (t : ℝ) :
    H.eval t = H.coeff 0 + H.coeff 1 * t + H.coeff 2 * t ^ 2 := by
  rw [eval_width_degree_three (hd.trans (by decide)),
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 2 < 3)), zero_mul, add_zero]

/-- A one-end spectrum in the four-contact diagram has a nondecreasing
residual from the first contact onwards. The signed inequality is imposed
on the same ordinary width that links its two corner spectra. -/
theorem twoPole_residual_monoOn {V L Q H : ℝ[X]} {a b c₁ c₂ u v : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u) (huv : u < v)
    (hvc : v < c₂) (hHd : H.natDegree ≤ 2)
    (hHn : ∀ t, 0 ≤ t → 0 ≤ H.eval t) (hHa : 0 < H.eval a)
    (hQ : ∀ t, Q.eval t = (t - u) ^ 2 * (t - v) ^ 2 * H.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (twoPoleReference c₁ c₂).eval t * V.eval t)
    (hL : ∀ t, 0 ≤ t → 0 ≤ L.eval t) (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hVd : 0 ≤ V.derivative.eval a)
    (hprice : (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 <
      V.eval b / ((u - b) * (v - b))) : MonotoneOn (fun t ↦ H.eval t) (Ici a) := by
  by_cases hdegree : H.natDegree = 2
  · let m := H.coeff 2
    have hml : H.leadingCoeff = m := by rw [← coeff_natDegree, hdegree]
    have hm₀ : H ≠ 0 := by rintro rfl; simp at hHa
    have hm : 0 < m := by
      rw [← hml]
      exact (residual_leadingCoeff_nonneg (by omega) hHn).lt_of_ne
        (leadingCoeff_ne_zero.mpr hm₀).symm
    let w := -H.coeff 1 / (2 * m)
    let δ := H.coeff 0 / m - w ^ 2
    have hform (t : ℝ) : H.eval t = m * ((w - t) ^ 2 + δ) := by
      rw [residual_eval_quadratic hHd]
      change H.coeff 0 + H.coeff 1 * t + m * t ^ 2 = _
      dsimp only [δ, w]
      field_simp [hm.ne']
      ring
    have hw : w < a := by
      by_contra! haw
      have hposδ := hHn w (ha.le.trans haw)
      rw [hform, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hposδ
      have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_right hposδ hm
      let d := Real.sqrt δ
      have htail (t : ℝ) : H.eval t = m * ((w - t) ^ 2 + d ^ 2) := by
        rw [hform, Real.sq_sqrt hδ]
      have hp : 0 < (w - a) ^ 2 + d ^ 2 := by
        rw [htail] at hHa
        exact pos_of_mul_pos_right hHa hm.le
      let tail (t : ℝ) := m * ((w - t) ^ 2 + d ^ 2)
      let R := twoPoleEarlyRatio tail c₁ c₂ u v
      have hR : R = fun t ↦ Q.eval t / (twoPoleReference c₁ c₂).eval t := by
        funext t
        rw [hQ, htail, twoPoleReference_eval]
        dsimp only [R, twoPoleEarlyRatio, tail]
        ring
      have hApos {t : ℝ} (ht : 0 < t) (htc : t < c₁) : 0 < (twoPoleReference c₁ c₂).eval t := by
        rw [twoPoleReference_eval]
        exact mul_pos (mul_pos ht (sub_pos.mpr htc))
          (sub_pos.mpr (htc.trans (hcu.trans (huv.trans hvc))))
      obtain ⟨hRa, hRb, hRd⟩ := width_contact_data_of_positive_reference ha hab hbc
        hApos hR hdiff hL hLa hLb
      have hopp := width_hermite_gt_twoPole_early_price (tail := tail)
        (j := (w - a) / ((w - a) ^ 2 + d ^ 2)) ha hab hbc hcu huv hvc
        (mul_pos hm hp) (div_nonneg (sub_nonneg.mpr haw) hp.le)
        (quadratic_tail_derivative hp) (quadratic_tail_ratio hm hp) hRa hRb hRd hVd
      exact hprice.not_gt hopp
    intro x hx y _ hxy
    change H.eval x ≤ H.eval y
    rw [hform x, hform y]
    apply mul_le_mul_of_nonneg_left _ hm.le
    refine add_le_add ?_ le_rfl
    have hxw : 0 ≤ x - w := sub_nonneg.mpr (hw.le.trans hx)
    have hsq := pow_le_pow_left₀ hxw (sub_le_sub_right hxy w) 2
    simpa only [← neg_sub x w, ← neg_sub y w, neg_sq] using hsq
  · have hd : H.natDegree < 2 := by omega
    have hlin : 0 ≤ H.coeff 1 := by
      by_cases hz : H.natDegree = 0
      · exact (coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < 1)).symm.le
      · have hd₁ : H.natDegree = 1 := by omega
        rw [← hd₁, coeff_natDegree]
        exact residual_leadingCoeff_nonneg (by omega) hHn
    have hquad : H.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt hd
    intro x _ y _ hxy
    simp only [residual_eval_quadratic hHd, hquad, zero_mul, add_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hlin)

end SPR.N7
