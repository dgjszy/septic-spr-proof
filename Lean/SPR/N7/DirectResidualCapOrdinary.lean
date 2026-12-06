import SPR.N7.DirectResidualCapDiscriminant

/-!
# From the genuine ordinary width to the cap discriminant

The cap parameter is the same product of the real residual root,
the quadratic's constant, and the physical origin coordinate.
The ordinary width test is taken in that coordinate, without a
change of root order or of the five actual contact readings.
-/

namespace SPR.N7

/-- The coefficient multiplying the ratio of the two real parameters. -/
noncomputable def directCapP (η v : ℝ) : ℝ :=
  (1 + η) * v ^ 2 + 3 * (1 + 2 * η) * v + 3 + 9 * η

/-- The coefficient multiplying the reciprocal parameter ratio. -/
noncomputable def directCapQ (η v : ℝ) : ℝ :=
  1 + η + 3 * (1 + 2 * η) * v + (3 + 9 * η) * v ^ 2

/-- The common constant in the exact ordinary expression. -/
noncomputable def directCapC (η p v : ℝ) : ℝ :=
  p + v ^ 2 / p + (10 + 20 * η) * v + 3 * (1 + 2 * η) * (1 + v ^ 2)

set_option maxHeartbeats 1300000 in
/-- The exact unscaled ordinary-width identity in the physical origin parameter. -/
theorem directCap_ordinary_identity {r h d η : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hd : 0 < d) :
    let X := r⁻¹ - r
    let A := h⁻¹ - h
    let v := r * h
    let p := d * v
    let z := r / h
    v * (d + d⁻¹ + 2 - (X ^ 2 - 3 * A * X + 3 * A ^ 2) -
      η * (X - 3 * A) ^ 2) =
        directCapC η p v - directCapP η v * z - directCapQ η v / z := by
  dsimp only
  unfold directCapC directCapP directCapQ
  field_simp [hr.ne', hh.ne', hd.ne']
  ring

set_option maxHeartbeats 1800000 in
/-- Eliminating the positive affine ratio gives one explicit ordinary
discriminant, with all removed factors accounted for. -/
theorem directCap_discriminant_identity {p v : ℝ} (hp : 0 < p) (hpv : v < p) :
    let η := p * v / (p - v) ^ 2
    directCapC η p v ^ 2 - 4 * directCapP η v * directCapQ η v =
      (p + v) ^ 2 / (p ^ 2 * (p - v) ^ 2) * directCapDiscriminant p v := by
  dsimp only
  unfold directCapC directCapP directCapQ directCapDiscriminant
  field_simp [hp.ne', (sub_pos.mpr hpv).ne']
  ring

/-- The same ordinary coefficient condition forces nonnegativity
of the explicit small discriminant. -/
theorem directCap_discriminant_nonneg {r h d : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hd : 1 < d)
    (hE : let X := r⁻¹ - r
          let A := h⁻¹ - h
          X ^ 2 - 3 * A * X + 3 * A ^ 2 + (d / (d - 1) ^ 2) * (X - 3 * A) ^ 2 ≤
            d + d⁻¹ + 2) :
    0 ≤ directCapDiscriminant (d * (r * h)) (r * h) := by
  let v := r * h
  let p := d * v
  let z := r / h
  let η := d / (d - 1) ^ 2
  have hd₀ := zero_lt_one.trans hd
  have hv : 0 < v := mul_pos hr hh
  have hp : 0 < p := mul_pos hd₀ hv
  have hpv : v < p := by simpa only [one_mul] using mul_lt_mul_of_pos_right hd hv
  have hz : 0 < z := div_pos hr hh
  have hη : 0 < η := div_pos hd₀ (sq_pos_of_pos (sub_pos.mpr hd))
  let P := directCapP η v
  let Q := directCapQ η v
  let C := directCapC η p v
  have hP : 0 < P := by unfold P directCapP; positivity
  have hQ : 0 < Q := by unfold Q directCapQ; positivity
  have hC : P * z + Q / z ≤ C := by
    have heq := directCap_ordinary_identity (η := η) hr hh hd₀
    have hn : 0 ≤ v * (d + d⁻¹ + 2 - ((r⁻¹ - r) ^ 2 - 3 * (h⁻¹ - h) * (r⁻¹ - r) +
        3 * (h⁻¹ - h) ^ 2) - η * ((r⁻¹ - r) - 3 * (h⁻¹ - h)) ^ 2) := by
      apply mul_nonneg hv.le
      dsimp only at hE
      change _ + η * _ ≤ _ at hE
      linarith only [hE]
    change _ = C - P * z - Q / z at heq
    rw [heq] at hn
    linarith only [hn]
  have hsum : 0 < P * z + Q / z := add_pos (mul_pos hP hz) (div_pos hQ hz)
  have hsq := (sq_le_sq₀ hsum.le (hsum.trans_le hC).le).mpr hC
  have he : P * z * (Q / z) = P * Q := by field_simp [hz.ne']
  have htest : 0 ≤ C ^ 2 - 4 * P * Q := by
    nlinarith only [hsq, sq_nonneg (P * z - Q / z), he]
  have hrel : η = p * v / (p - v) ^ 2 := by
    have hp' : p - v = (d - 1) * v := by unfold p; ring
    rw [hp']
    unfold η p
    field_simp [(sub_pos.mpr hd).ne', hv.ne']
  have h := directCap_discriminant_identity hp hpv
  change directCapC (p * v / (p - v) ^ 2) p v ^ 2 -
    4 * directCapP (p * v / (p - v) ^ 2) v * directCapQ (p * v / (p - v) ^ 2) v = _ at h
  rw [← hrel] at h
  change C ^ 2 - 4 * P * Q = _ at h
  rw [h] at htest
  exact nonneg_of_mul_nonneg_right htest
    (div_pos (sq_pos_of_pos (add_pos hp hv)) (mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos (sub_pos.mpr hpv))))

end SPR.N7
