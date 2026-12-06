import SPR.N7.EightTailPrice

/-!
# Price comparison in the projective chart

The chart sends the two reference zeros to zero and infinity. At the
negative reflected coordinate the normalized price is strictly less
than at the upper tail coordinate.
-/

namespace SPR.N7

/-- The price normalized at the reference pole, in projective coordinates. -/
noncomputable def eightTailChartPrice (B D P Q T k g : ℝ) (ξ : ℂ) (x : ℝ) : ℝ :=
  ((x - g) * (x + B) ^ 2 * (x + D) ^ 2 * ‖(x : ℂ) - ξ‖ ^ 2) /
    ((x - 1) * (x - k) ^ 3 * (x + P) * (x - Q) * (x - T))

private theorem reflected_norm_bound {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z)
    (ξ : ℂ) (hM : Z < ‖ξ‖) :
    ‖((-X : ℝ) : ℂ) - ξ‖ / ‖(Z : ℂ) - ξ‖ ≤ (X + ‖ξ‖) / (‖ξ‖ - Z) := by
  have hleft : ‖((-X : ℝ) : ℂ) - ξ‖ ≤ X + ‖ξ‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hX] using
      (norm_sub_le (((-X : ℝ) : ℂ)) ξ)
  have hright : ‖ξ‖ - Z ≤ ‖(Z : ℂ) - ξ‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ, norm_sub_rev ξ (Z : ℂ)] using
      (norm_sub_norm_le ξ (Z : ℂ))
  exact div_le_div₀ (by positivity) hleft (sub_pos.mpr hM) hright

private theorem early_power_ratio {X B k : ℝ} (hB : 0 ≤ B) (hBX : B < X) (hk : 0 ≤ k) :
    (X - B) ^ 2 / (X + k) ^ 3 ≤ 1 / X := by
  have hX := hB.trans_lt hBX
  apply (div_le_div_iff₀ (pow_pos (by linarith) _) hX).mpr
  calc
    (X - B) ^ 2 * X ≤ X ^ 2 * X :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) hX.le
    _ = X ^ 3 := by ring
    _ ≤ 1 * (X + k) ^ 3 := by simpa using pow_le_pow_left₀ hX.le (by linarith) 3

private theorem late_power_ratio {Z B k : ℝ} (hB : 0 ≤ B) (hk : 0 ≤ k) (hkZ : k < Z) :
    (Z - k) ^ 3 / (Z + B) ^ 2 ≤ Z := by
  have hZ := hk.trans_lt hkZ
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
  calc
    (Z - k) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = Z * Z ^ 2 := by ring
    _ ≤ Z * (Z + B) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ.le (by linarith) _) hZ.le

set_option maxHeartbeats 600000 in
/-- The reflected chart point is strictly cheaper than the tail point,
provided the remaining complex factor has the required modulus. -/
theorem eightTailChartPrice_reflection {B D P Q T k g Z : ℝ} (ξ : ℂ)
    (hB : 0 < B) (hBD : B < D) (hDP : D < P) (hk : 0 < k) (hkg : k < g)
    (hg : g < 1) (hZ : 1 < Z) (hZT : Z < T) (hTQ : T < Q) (hM : T * P / D ≤ ‖ξ‖) :
    eightTailChartPrice B D P Q T k g ξ (-(T * P / Z)) <
      eightTailChartPrice B D P Q T k g ξ Z := by
  let X := T * P / Z
  let M := ‖ξ‖
  have hD := hB.trans hBD
  have hP := hD.trans hDP
  have hz : 0 < Z := by linarith
  have hXP : P < X := (lt_div_iff₀ hz).mpr (by
    simpa [mul_comm] using mul_lt_mul_of_pos_right hZT hP)
  have hx := hP.trans hXP
  have hq : 0 < Q := hz.trans (hZT.trans hTQ)
  have ht : 0 < T := hz.trans hZT
  have hXsubP := sub_pos.mpr hXP
  have hTsubZ := sub_pos.mpr hZT
  have hZsubg : 0 < Z - g := sub_pos.mpr (hg.trans hZ)
  have hZsubone : 0 < Z - 1 := sub_pos.mpr hZ
  have hZsubk : 0 < Z - k := sub_pos.mpr (hkg.trans (hg.trans hZ))
  have hQsubZ : 0 < Q - Z := sub_pos.mpr (hZT.trans hTQ)
  have hQaddX := add_pos hq hx
  have hZM : Z < M := by
    apply lt_of_lt_of_le _ hM
    apply (lt_div_iff₀ hD).mpr
    exact (mul_lt_mul_of_pos_left hDP hz).trans (mul_lt_mul_of_pos_right hZT hP)
  have hnegative : 0 < ‖(Z : ℂ) - ξ‖ := by
    have hm := norm_sub_norm_le ξ (Z : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, norm_sub_rev ξ (Z : ℂ)] at hm
    exact (sub_pos.mpr hZM).trans_le hm
  let A := (X - D) ^ 2 / (X - P) * (T - Z)
  let C := (Z + D) ^ 2 * (X + T) / (Z + P)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hcritical : A * ((X + M) / (M - Z)) ^ 2 * (1 / X) * Z ≤ C := by
    have h := eightTail_critical_product_le hD hDP hz hZT hM
    change A * ((X + M) / (M - Z)) ^ 2 * (Z * (Z + P)) ≤ (Z + D) ^ 2 * X * (X + T) at h
    have hdiv : A * ((X + M) / (M - Z)) ^ 2 * Z / X ≤ C := by
      unfold C
      apply (div_le_div_iff₀ hx (add_pos hz hP)).mpr
      convert h using 1 <;> ring
    convert hdiv using 1 <;> ring
  let L := (X + g) / (X + 1) * ((Z - 1) / (Z - g)) * ((Q - Z) / (Q + X))
  let U := (X - B) ^ 2 / (X + k) ^ 3 * ((Z - k) ^ 3 / (Z + B) ^ 2)
  let N := ‖((-X : ℝ) : ℂ) - ξ‖ / ‖(Z : ℂ) - ξ‖
  have hL₁ : 0 ≤ (X + g) / (X + 1) := div_nonneg (add_pos hx (hk.trans hkg)).le (by positivity)
  have hL₂ : 0 ≤ (Z - 1) / (Z - g) := div_nonneg hZsubone.le hZsubg.le
  have hL₃ : 0 ≤ (Q - Z) / (Q + X) := div_nonneg hQsubZ.le hQaddX.le
  have hL : L < 1 := by
    have h₁ := (div_le_one (by positivity : 0 < X + 1)).mpr (by linarith : X + g ≤ X + 1)
    have h₂ := (div_le_one (by linarith : 0 < Z - g)).mpr (by linarith : Z - 1 ≤ Z - g)
    have h₃ := (div_lt_one (by positivity : 0 < Q + X)).mpr (by linarith : Q - Z < Q + X)
    calc
      L ≤ 1 * 1 * ((Q - Z) / (Q + X)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ hL₂ zero_le_one) hL₃
      _ < 1 := by simpa using h₃
  have hU : U ≤ (1 / X) * Z := by
    apply mul_le_mul (early_power_ratio hB.le (hBD.trans (hDP.trans hXP)) hk.le)
      (late_power_ratio hB.le hk.le (by linarith))
    · positivity
    · positivity
  have hN := pow_le_pow_left₀ (show 0 ≤ N by dsimp [N]; positivity)
    (reflected_norm_bound hx hz ξ hZM) 2
  have hprod : A * N ^ 2 * U ≤ C := by
    calc
      A * N ^ 2 * U ≤ A * ((X + M) / (M - Z)) ^ 2 * ((1 / X) * Z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN hA) hU (by dsimp [U]; positivity)
          (by positivity)
      _ ≤ C := by rw [← mul_assoc]; exact hcritical
  have hstrict : L * (A * N ^ 2 * U) < C :=
    (mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hL₁ hL₂) hL₃)).trans_lt
      (by simpa using mul_lt_mul_of_pos_right hL hC)
  change eightTailChartPrice B D P Q T k g ξ (-X) < eightTailChartPrice B D P Q T k g ξ Z
  have hprice : 0 < eightTailChartPrice B D P Q T k g ξ Z := by
    unfold eightTailChartPrice
    apply div_pos (by positivity)
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hZT.trans hTQ))) (sub_neg.mpr hZT)
  have heq : eightTailChartPrice B D P Q T k g ξ (-X) /
      eightTailChartPrice B D P Q T k g ξ Z = L * (A * N ^ 2 * U) / C := by
    have negSub (a b : ℝ) : -a - b = -(a + b) := by ring
    have negAdd (a b : ℝ) : -a + b = -(a - b) := by ring
    have flip (a b : ℝ) : a - b = -(b - a) := by ring
    have negCube (a : ℝ) : (-a) ^ 3 = -(a ^ 3) := by ring
    unfold eightTailChartPrice L A N U C
    rw [negSub X g, negAdd X B, negAdd X D, negSub X 1, negSub X k,
      negAdd X P, negSub X Q, negSub X T, flip Z Q, flip Z T, add_comm X Q]
    simp only [neg_sq, negCube, div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow, inv_inv,
      inv_neg, neg_mul, mul_neg, neg_neg]
    generalize X + T = xT, X + 1 = xOne, Q + X = qX, ‖(Z : ℂ) - ξ‖ = zNorm,
      Z + B = zB, Z + D = zD, X + k = xK, Z - g = zg, X - P = xP, Z + P = zP,
      X + g = xg, ‖((-X : ℝ) : ℂ) - ξ‖ = xNorm, Z - k = zk, X - B = xB,
      X - D = xD, Q - Z = qZ, T - Z = tZ, Z - 1 = zOne
    ring
  apply (div_lt_one hprice).mp
  rw [heq]
  exact (div_lt_one hC).mpr hstrict

end SPR.N7
