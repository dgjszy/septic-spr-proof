import SPR.N7.Widths

/-!
# The middle-frequency bound for the eight-positive tail price

The middle point in the projective chart lies at `-X` with
`X = TP / Z`, where `Z` represents the tail point. The critical
product in the price comparison equals one at the lower modulus
bound `TP / D` and decreases as the modulus increases.
-/

namespace SPR.N7

open Polynomial SPR.General

private theorem eightTail_critical_product_identity {D P T Z : ℝ}
    (hD : 0 < D) (hDP : D < P) (hZ : 0 < Z) (hZT : Z < T) :
    let X := T * P / Z
    let M := T * P / D
    (X - D) ^ 2 / (X - P) * (T - Z) * ((X + M) / (M - Z)) ^ 2 *
      (Z * (Z + P)) = (Z + D) ^ 2 * X * (X + T) := by
  let X := T * P / Z
  let M := T * P / D
  have hP : 0 < P := hD.trans hDP
  have hT : 0 < T := hZ.trans hZT
  have hDZ : D * Z < T * P :=
    (mul_lt_mul_of_pos_right hDP hZ).trans (by simpa [mul_comm] using mul_lt_mul_of_pos_left hZT hP)
  have hMZ : Z < M := (lt_div_iff₀ hD).mpr (by simpa [mul_comm] using hDZ)
  have hE : X - D = D * (M - Z) / Z := by
    unfold X M
    field_simp
  have hF : X + M = M * (D + Z) / Z := by
    unfold X M
    field_simp
  have hG : X - P = P * (T - Z) / Z := by
    unfold X
    field_simp
  have hH : X + T = T * (P + Z) / Z := by
    unfold X
    field_simp
  change (X - D) ^ 2 / (X - P) * (T - Z) * ((X + M) / (M - Z)) ^ 2 *
      (Z * (Z + P)) = (Z + D) ^ 2 * X * (X + T)
  rw [hE, hF, hG, hH]
  have hcancel : (D * (M - Z) / Z) ^ 2 / (P * (T - Z) / Z) * (T - Z) *
      (M * (D + Z) / Z / (M - Z)) ^ 2 = D ^ 2 * M ^ 2 * (D + Z) ^ 2 / (P * Z ^ 3) := by
    field_simp [hZ.ne', hP.ne', (sub_pos.mpr hZT).ne', (sub_pos.mpr hMZ).ne']
  rw [hcancel]
  unfold M X
  field_simp [hD.ne', hZ.ne', hP.ne']
  ring

/-- The critical reflected price product is bounded by its exact
value at the lower modulus bound. -/
theorem eightTail_critical_product_le {D P T Z M : ℝ}
    (hD : 0 < D) (hDP : D < P) (hZ : 0 < Z) (hZT : Z < T) (hM : T * P / D ≤ M) :
    let X := T * P / Z
    (X - D) ^ 2 / (X - P) * (T - Z) * ((X + M) / (M - Z)) ^ 2 *
      (Z * (Z + P)) ≤ (Z + D) ^ 2 * X * (X + T) := by
  let X := T * P / Z
  let M₀ := T * P / D
  have hP : 0 < P := hD.trans hDP
  have hT : 0 < T := hZ.trans hZT
  have hXP : P < X := (lt_div_iff₀ hZ).mpr
    (by simpa [mul_comm] using mul_lt_mul_of_pos_right hZT hP)
  have hX : 0 < X := hP.trans hXP
  have hM₀ : 0 < M₀ := div_pos (mul_pos hT hP) hD
  have hM₀Z : Z < M₀ := (lt_div_iff₀ hD).mpr (by
    have h := (mul_lt_mul_of_pos_right hDP hZ).trans (mul_lt_mul_of_pos_left hZT hP)
    simpa [mul_comm] using h)
  have hMZ : Z < M := hM₀Z.trans_le hM
  have hratio : (X + M) / (M - Z) ≤ (X + M₀) / (M₀ - Z) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hMZ) (sub_pos.mpr hM₀Z)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (add_pos hX hZ).le]
  have hpos : 0 ≤ (X + M) / (M - Z) :=
    div_nonneg (add_pos hX (hM₀.trans_le hM)).le (sub_nonneg.mpr hMZ.le)
  have hsq := pow_le_pow_left₀ hpos hratio 2
  have hleft : 0 ≤ (X - D) ^ 2 / (X - P) * (T - Z) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hXP.le)) (sub_nonneg.mpr hZT.le)
  have hright : 0 ≤ Z * (Z + P) := (mul_pos hZ (add_pos hZ hP)).le
  change _ ≤ (Z + D) ^ 2 * X * (X + T)
  calc
    (X - D) ^ 2 / (X - P) * (T - Z) * ((X + M) / (M - Z)) ^ 2 * (Z * (Z + P)) ≤
        (X - D) ^ 2 / (X - P) * (T - Z) * ((X + M₀) / (M₀ - Z)) ^ 2 * (Z * (Z + P)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hleft) hright
    _ = _ := eightTail_critical_product_identity hD hDP hZ hZT

/-- A cheaper middle read on the same upper-corner spectrum contradicts
a tail contact when the ordinary odd width divided by the squared
frequency coordinate squared is nonincreasing. -/
theorem eightTail_width_contradiction {K : Box 7} {P S : ℝ[X]} {d z : ℝ}
    (hd : 0 < d) (hdz : d < z) (hPd : P.eval d < 0) (hPz : P.eval z < 0)
    (hweak : 0 ≤ S.eval d + d * P.eval d * (oddWidth K).eval d)
    (hcontact : S.eval z + z * P.eval z * (oddWidth K).eval z = 0)
    (hprice : S.eval d / (-d ^ 3 * P.eval d) < S.eval z / (-z ^ 3 * P.eval z)) :
    False := by
  have hz := hd.trans hdz
  have hd₀ : 0 < -d ^ 3 * P.eval d :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hd _)) hPd
  have hz₀ : 0 < -z ^ 3 * P.eval z :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hz _)) hPz
  have hVd : (oddWidth K).eval d / d ^ 2 ≤ S.eval d / (-d ^ 3 * P.eval d) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hd) hd₀).mpr
    nlinarith only [mul_nonneg hweak (sq_nonneg d)]
  have hVz : S.eval z / (-z ^ 3 * P.eval z) = (oddWidth K).eval z / z ^ 2 := by
    apply (div_eq_div_iff hz₀.ne' (sq_pos_of_pos hz).ne').mpr
    linear_combination z ^ 2 * hcontact
  have hc := hVd.trans_lt (hprice.trans_eq hVz)
  exact hc.not_ge (oddWidth_div_sq_antitone K hd hdz.le)

end SPR.N7
