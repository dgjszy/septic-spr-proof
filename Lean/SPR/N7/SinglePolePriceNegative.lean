import SPR.N7.SinglePolePriceNumerator
import SPR.N7.PoleInterpolation
import SPR.N7.EndProjectiveNormalization

/-!
# Selecting a common early comparison point

The two strictly positive early amplitudes give an explicit point
between zero and the first reference pole. At that point the same
square in the three-term price identity vanishes.
-/

namespace SPR.N7

/-- The strict baseline with positive early values supplies one
actual comparison point for the negative signed sum. -/
theorem fourHeight_signed_sum_of_price {u v z₀ z₁ z₂ : ℝ}
    (hu : 0 < u) (huv : u < v) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 ≤ z₂)
    (hprice : (v - u) * Real.sqrt z₀ + v * Real.sqrt z₁ < u * Real.sqrt z₂) :
    ∃ f : ℝ, 0 < f ∧ f < u ∧
      z₀ / (u * v * f) + z₁ / (u * (v - u) * (u - f)) -
        z₂ / (v * (v - u) * (v - f)) < 0 := by
  let A := Real.sqrt z₀
  let B := Real.sqrt z₁
  let C := Real.sqrt z₂
  have hv := hu.trans huv
  have hA : 0 < A := Real.sqrt_pos.mpr hz₀
  have hB : 0 < B := Real.sqrt_pos.mpr hz₁
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = z₀ := Real.sq_sqrt hz₀.le
  have hB2 : B ^ 2 = z₁ := Real.sq_sqrt hz₁.le
  have hC2 : C ^ 2 = z₂ := Real.sq_sqrt hz₂
  have hAB := add_pos hA hB
  let f := u * A / (A + B)
  have hf : 0 < f := div_pos (mul_pos hu hA) hAB
  have hfu : f < u := by
    apply (div_lt_iff₀ hAB).mpr
    nlinarith only [mul_pos hu hB]
  have huf := sub_pos.mpr hfu
  have hvf := sub_pos.mpr (hfu.trans huv)
  have hvu := sub_pos.mpr huv
  have hbalance : (u - f) * A - f * B = 0 := by
    unfold f
    field_simp [hAB.ne']
    ring
  have hsq : ((v - u) * A + v * B) ^ 2 < u ^ 2 * z₂ := by
    rw [← hC2, ← mul_pow]
    exact (sq_lt_sq₀ (add_nonneg (mul_nonneg hvu.le hA.le) (mul_nonneg hv.le hB.le))
      (mul_nonneg hu.le hC)).mpr hprice
  let L := u * (v - u) * (v - f) * z₀ / f + u * v * (v - f) * z₁ / (u - f)
  have hgap : L - ((v - u) * A + v * B) ^ 2 =
      v * (v - u) * (((u - f) * A - f * B) ^ 2 / (f * (u - f))) := by
    unfold L
    rw [← hA2, ← hB2]
    field_simp [hf.ne', huf.ne']
    ring
  rw [hbalance] at hgap
  have hLe : L = ((v - u) * A + v * B) ^ 2 := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, sub_eq_zero] using hgap
  refine ⟨f, hf, hfu, ?_⟩
  have hp : 0 < u ^ 2 * v * (v - u) * (v - f) :=
    mul_pos (mul_pos (mul_pos (pow_pos hu 2) hv) hvu) hvf
  apply neg_of_mul_neg_left _ hp.le
  have he : (z₀ / (u * v * f) + z₁ / (u * (v - u) * (u - f)) -
        z₂ / (v * (v - u) * (v - f))) * (u ^ 2 * v * (v - u) * (v - f)) =
      L - u ^ 2 * z₂ := by
    unfold L
    field_simp [hf.ne', hu.ne', hv.ne', hvu.ne', hvf.ne', huf.ne']
  rw [he, hLe]
  exact sub_neg.mpr hsq

end SPR.N7

/-!
# A strict single-pole price has the required negative quadratic sample

At the three reference poles the quadratic numerator has the
three actual ratio readings. The proper partial-fraction formula
evaluates it at the common early point selected by the strict price.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

/-- In the normalized single-pole chart the quadratic numerator has
a negative reading strictly before the first positive reference pole. -/
theorem singlePole_price_negative_sample {u l m v : ℝ} {H I U N : ℝ[X]}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hN : N.natDegree ≤ 2)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U =
      singlePoleContactPair l m ^ 2 * I)
    (hEq : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I) - singlePoleReference u v * singlePoleAffine (a * I.coeff 2) = (1 - X) * N)
    (hz₀ : 0 < singlePoleRatio l m 1 0 * H.eval 0)
    (hz₁ : 0 < singlePoleRatio l m 1 u * H.eval u)
    (hz₂ : 0 ≤ singlePoleRatio l m 1 v * H.eval v)
    (hprice : (v - u) * Real.sqrt (singlePoleRatio l m 1 0 * H.eval 0) +
      v * Real.sqrt (singlePoleRatio l m 1 u * H.eval u) <
        u * Real.sqrt (singlePoleRatio l m 1 v * H.eval v)) :
    ∃ f ∈ Ioo 0 u, N.eval f < 0 := by
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  let a := G.eval 1
  let z := fun t : ℝ ↦ singlePoleRatio l m 1 t * H.eval t
  let p : Fin 3 → ℝ := ![0, u, v]
  have huv := hul.trans (hlm.trans hmv)
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hv₀ := hu.trans huv
  have hG (t : ℝ) : G.eval t = (t - l) * (t - m) := by
    simp only [G, singlePoleContactPair, eval_mul, eval_sub, eval_C, eval_X]
  have hT (t : ℝ) : T.eval t = t * (t - u) * (t - v) := by
    simp only [T, singlePoleReference, eval_mul, eval_sub, eval_C, eval_X]
  have ha : 0 < a := by
    change 0 < G.eval 1
    rw [hG]
    exact mul_pos (sub_pos.mpr (hlm.trans (hmv.trans hv))) (sub_pos.mpr (hmv.trans hv))
  have hval {t : ℝ} (ht : t = 0 ∨ t = u ∨ t = v) : N.eval t = a * z t := by
    have htz : T.eval t = 0 := by rcases ht with h | h | h <;> simp [h, hT]
    have ht₁ : t < 1 := by
      rcases ht with rfl | rfl | rfl
      · exact hv₀.trans hv
      · exact huv.trans hv
      · exact hv
    have hG₀ : G.eval t ≠ 0 := by
      rw [hG]
      rcases ht with rfl | rfl | rfl
      · exact mul_ne_zero (sub_ne_zero.mpr hl.ne) (sub_ne_zero.mpr hm.ne)
      · exact mul_ne_zero (sub_ne_zero.mpr hul.ne) (sub_ne_zero.mpr (hul.trans hlm).ne)
      · exact mul_ne_zero (sub_ne_zero.mpr (hlm.trans hmv).ne.symm) (sub_ne_zero.mpr hmv.ne.symm)
    have hh := congrArg (eval t) hS
    have hn := congrArg (eval t) hEq
    change ((1 - X) ^ 2 * H + T * U).eval t = (G ^ 2 * I).eval t at hh
    change (C a * (G * I) - T * singlePoleAffine (a * I.coeff 2)).eval t =
      ((1 - X) * N).eval t at hn
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C,
      htz, zero_mul, add_zero, sub_zero] at hh hn
    let w := 1 - t
    let g := G.eval t
    have hw : 0 < w := sub_pos.mpr ht₁
    change w ^ 2 * H.eval t = g ^ 2 * I.eval t at hh
    change a * (g * I.eval t) = w * N.eval t at hn
    have hz : z t = w / g * H.eval t := by
      unfold z singlePoleRatio w g
      rw [hG]
    have he : w * (g * N.eval t) = w * (a * w * H.eval t) := by
      linear_combination -g * hn - a * hh
    have hh' := mul_left_cancel₀ hw.ne' he
    calc
      N.eval t = (a * w * H.eval t) / g := (eq_div_iff hG₀).mpr (by linear_combination hh')
      _ = _ := by rw [hz]; ring
  obtain ⟨f, hf, hfu, hsum⟩ := fourHeight_signed_sum_of_price hu huv hz₀ hz₁ hz₂ hprice
  have hp : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · exact hu
    · exact hv₀
    · exact huv
  have hTm : T.Monic := (monic_X.mul (monic_X_sub_C u)).mul (monic_X_sub_C v)
  have hTform : T = C T.leadingCoeff * nodeProduct p := by
    rw [hTm.leadingCoeff, map_one, one_mul, nodeProduct, Fin.prod_univ_three]
    simp [T, singlePoleReference, p]
  have hTf : 0 < T.eval f := by
    rw [hT, mul_assoc]
    exact mul_pos hf (mul_pos_of_neg_of_neg (sub_neg.mpr hfu) (sub_neg.mpr (hfu.trans huv)))
  have hN' : N.natDegree < Fintype.card (Fin 3) := by simpa using Nat.lt_succ_of_le hN
  have he := eval_div_eq_poleSum hp.injective hTm.ne_zero hTform hN' hTf.ne'
  have hD₀ : T.derivative.eval 0 = u * v := by
    simp [T, singlePoleReference, derivative_mul, derivative_sub]
  have hD₁ : T.derivative.eval u = -(u * (v - u)) := by
    simp [T, singlePoleReference, derivative_mul, derivative_sub]
    ring
  have hD₂ : T.derivative.eval v = v * (v - u) := by
    simp [T, singlePoleReference, derivative_mul, derivative_sub]
  rw [poleSum, Fin.sum_univ_three] at he
  change N.eval f / T.eval f =
    N.eval 0 / T.derivative.eval 0 / (f - 0) + N.eval u / T.derivative.eval u / (f - u) +
      N.eval v / T.derivative.eval v / (f - v) at he
  simp only [sub_zero] at he
  rw [hval (Or.inl rfl), hval (Or.inr (Or.inl rfl)), hval (Or.inr (Or.inr rfl)),
    hD₀, hD₁, hD₂, ← neg_sub u f, ← neg_sub v f] at he
  have hn : N.eval f / T.eval f < 0 := by
    have hs := mul_neg_of_pos_of_neg ha hsum
    rw [he]
    change a * z 0 / (u * v) / f + a * z u / -(u * (v - u)) / -(u - f) +
      a * z v / (v * (v - u)) / -(v - f) < 0
    simpa only [div_div, div_neg, neg_mul, neg_div, neg_neg, mul_sub, mul_add, mul_div_assoc, mul_neg,
      sub_eq_add_neg, z] using hs
  have h := mul_neg_of_neg_of_pos hn hTf
  rw [div_mul_cancel₀ _ hTf.ne'] at h
  exact ⟨f, ⟨hf, hfu⟩, h⟩

end SPR.N7
