import SPR.N7.SinglePoleNegativeToPrice

/-!
# Monotone transport of the exact early price

At a fixed contact geometry the first and second readings
enter with positive coefficients and the late reading enters
with a negative coefficient. The same comparison holds after
a common positive normalization of the transported spectrum.
-/

namespace SPR.N7

open Polynomial

/-- Fixed geometry, two lower early values, and the same late
value give a lower exact price at the original test point. -/
theorem singlePole_price_le_of_residual_transport {x u l m v s : ℝ}
    {H I U N H' I' U' N' : ℝ[X]}
    (hx : 0 < x) (hxu : x < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hN : N.natDegree ≤ 2) (hN' : N'.natDegree ≤ 2)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U =
      singlePoleContactPair l m ^ 2 * I)
    (hS' : (1 - X) ^ 2 * H' + singlePoleReference u v * U' =
      singlePoleContactPair l m ^ 2 * I')
    (hEq : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I) - singlePoleReference u v * singlePoleAffine (a * I.coeff 2) = (1 - X) * N)
    (hEq' : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I') - singlePoleReference u v * singlePoleAffine (a * I'.coeff 2) =
        (1 - X) * N')
    (h₀ : s * H'.eval 0 ≤ H.eval 0) (h₁ : s * H'.eval u ≤ H.eval u)
    (h₂ : s * H'.eval v = H.eval v) : s * N'.eval x ≤ N.eval x := by
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  let R := singlePoleRatio l m 1
  let d₀ := u * v * x
  let d₁ := u * (v - u) * (u - x)
  let d₂ := v * (v - u) * (v - x)
  have hu := hx.trans hxu
  have huv := hul.trans (hlm.trans hmv)
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hv₀ := hm.trans hmv
  have ha : 0 < G.eval 1 := by
    simpa only [G, singlePoleContactPair, eval_mul, eval_sub, eval_C, eval_X] using
      mul_pos (sub_pos.mpr (hlm.trans (hmv.trans hv))) (sub_pos.mpr (hmv.trans hv))
  have hTx : 0 < T.eval x := by
    simp only [T, singlePoleReference, eval_mul, eval_sub, eval_X, eval_C, mul_assoc]
    exact mul_pos hx (mul_pos_of_neg_of_neg (sub_neg.mpr hxu) (sub_neg.mpr (hxu.trans huv)))
  have hR₀ : 0 ≤ R 0 := div_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hl.le) (sub_nonpos.mpr hm.le))
  have hR₁ : 0 ≤ R u := div_nonneg (sub_nonneg.mpr (huv.trans hv).le)
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hul.le)
      (sub_nonpos.mpr (hul.trans hlm).le))
  have hd₀ : 0 ≤ d₀ := (mul_pos (mul_pos hu hv₀) hx).le
  have hd₁ : 0 ≤ d₁ := (mul_pos (mul_pos hu (sub_pos.mpr huv)) (sub_pos.mpr hxu)).le
  have hc₀ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hR₀) hd₀
  have hc₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hR₁) hd₁
  have hread : N.eval x / T.eval x =
      G.eval 1 * (R 0 * H.eval 0 / d₀ + R u * H.eval u / d₁ - R v * H.eval v / d₂) :=
    singlePole_early_price_identity hx hxu hul hlm hmv hv hN hS hEq
  have hread' : N'.eval x / T.eval x =
      G.eval 1 * (R 0 * H'.eval 0 / d₀ + R u * H'.eval u / d₁ - R v * H'.eval v / d₂) :=
    singlePole_early_price_identity hx hxu hul hlm hmv hv hN' hS' hEq'
  have hs' :
      s * (R 0 * H'.eval 0 / d₀ + R u * H'.eval u / d₁ - R v * H'.eval v / d₂) ≤
        R 0 * H.eval 0 / d₀ + R u * H.eval u / d₁ - R v * H.eval v / d₂ := by
    calc
      _ = R 0 * (s * H'.eval 0) / d₀ + R u * (s * H'.eval u) / d₁ -
          R v * (s * H'.eval v) / d₂ := by ring
      _ ≤ _ := by rw [h₂]; exact sub_le_sub_right (add_le_add hc₀ hc₁) _
  apply (div_le_div_iff_of_pos_right hTx).mp
  rw [mul_div_assoc, hread', hread, mul_left_comm s]
  exact mul_le_mul_of_nonneg_left hs' ha.le

end SPR.N7
