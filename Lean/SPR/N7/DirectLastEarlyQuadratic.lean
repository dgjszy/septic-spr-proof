import SPR.N7.DirectResidualFirstContact

/-!
# The original early contacts in their joint quadratic window

The two ordinary width coefficients bound the joint three-factor
readout. On the large residual-center branch its ratio is at most
the cube of the contact parameter. Keeping both adjacent reference
factors then gives the precise early quadratic inequality.
-/

namespace SPR.N7

/-- The ordinary width bounds the centered tilt of all three
residual factors on the same early sheet. -/
theorem directLast_theta_bound {r X A d s : ℝ} (hd : 0 ≤ d)
    (hrX : r ^ 2 + X * r = 1)
    (hs : (1 - d) * s = d * (X - 3 * A))
    (hW : 0 ≤ (1 + d) ^ 2 - s ^ 2 - d * (X ^ 2 - 3 * A * X + 3 * A ^ 2)) :
    let θ := s / (1 + d)
    (θ - r) * (θ + r + (1 - d) / (1 + d) * X) ≤
      d / (1 + d) ^ 2 * (2 * (1 + d) * (1 - r ^ 2) - 3 * A ^ 2) := by
  have hD : 0 < 1 + d := by positivity
  dsimp only
  field_simp [hD.ne']
  linear_combination hW + X * hs + (d ^ 2 - 1) * hrX

/-- In the branch beyond the large residual-center cutoff, the three
coefficients of the joint upper estimate have their required signs. -/
theorem directLast_large_center_joint_coeff {r X A d s : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hA₂ : 4 < 3 * A ^ 2)
    (hd : 0 < d) (hd₁ : d < 1) (hs₀ : 0 < s)
    (hrX : r ^ 2 + X * r = 1)
    (hs : (1 - d) * s = d * (X - 3 * A))
    (hW : 0 ≤ (1 + d) ^ 2 - s ^ 2 - d * (X ^ 2 - 3 * A * X + 3 * A ^ 2)) :
    s < r * (1 + d) ∧ 0 ≤ d - s * r := by
  let θ := s / (1 + d)
  have hD : 0 < 1 + d := by positivity
  have hX : 3 * A < X := by
    have h := mul_pos (sub_pos.mpr hd₁) hs₀
    rw [hs] at h
    exact sub_pos.mp (pos_of_mul_pos_right h hd.le)
  have hX₀ : 0 < X := (mul_pos (by norm_num) hA).trans hX
  have hθ₀ : 0 < θ := div_pos hs₀ hD
  have hb : 0 < θ + r + (1 - d) / (1 + d) * X := by positivity
  have hstrict : 2 * (1 + d) * (1 - r ^ 2) - 3 * A ^ 2 < 0 := by
    have hh := mul_nonneg (mul_pos (by norm_num : 0 < (2 : ℝ)) hD).le (sq_nonneg r)
    linarith only [hh, hd₁, hA₂]
  have hT := directLast_theta_bound hd.le hrX hs hW
  have hneg := hT.trans_lt (mul_neg_of_pos_of_neg (div_pos hd (pow_pos hD 2)) hstrict)
  have hθ : θ < r := sub_neg.mp (neg_of_mul_neg_left hneg hb.le)
  have hsr : s < r * (1 + d) := (div_lt_iff₀ hD).mp hθ
  refine ⟨hsr, ?_⟩
  have hXr : 0 < X * r := mul_pos hX₀ hr
  have hr₂ : 0 < 1 - r ^ 2 := by linarith only [hXr, hrX]
  by_cases hdl : r ^ 2 / (1 - r ^ 2) ≤ d
  · have h := (div_le_iff₀ hr₂).mp hdl
    have h' := mul_lt_mul_of_pos_right hsr hr
    nlinarith only [h, h']
  have hA₁ : 1 < A := by
    by_contra! h
    have h' := (sq_le_sq₀ hA.le zero_le_one).mpr h
    nlinarith only [hA₂, h']
  have hr₃ : r < 1 / 3 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hX₀.le
    nlinarith only [hh, hrX, hX, hA₁, sq_nonneg r]
  have hbnd : r ^ 2 / (1 - r ^ 2) ≤ r ^ 2 + 3 * A * r := by
    apply (div_le_iff₀ hr₂).mpr
    have hSq : r ^ 2 ≤ 1 / 9 := by
      have h := (sq_le_sq₀ hr.le (by norm_num : (0 : ℝ) ≤ 1 / 3)).mpr hr₃.le
      norm_num at h ⊢
      exact h
    have hl : r ^ 3 ≤ 1 / 27 := by
      have h := pow_le_pow_left₀ hr.le hr₃.le 3
      norm_num at h ⊢
      exact h
    have h₁ : r ^ 3 ≤ 3 * A * (1 - r ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hA₁.le hr₂.le
      nlinarith only [h, hl, hSq]
    nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr h₁)]
  have hds : d < r ^ 2 + 3 * A * r := (lt_of_not_ge hdl).trans_le hbnd
  have hprod : (1 - d) * (d - s * r) = d * (r ^ 2 + 3 * A * r - d) := by
    linear_combination -r * hs - d * hrX
  have hpos : 0 < (1 - d) * (d - s * r) := hprod.symm ▸ mul_pos hd (sub_pos.mpr hds)
  exact (pos_of_mul_pos_right hpos (sub_nonneg.mpr hd₁.le)).le

/-- The joint readout has an exact deficit polynomial at the original early contact. -/
theorem directLast_joint_deficit {q r d s : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hden : 0 < 1 - s * q + d * q ^ 2) :
    let t := q - q⁻¹
    1 - directCayley r q * ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) / q ^ 3 =
      (q + q⁻¹) * (d * r * t ^ 2 + (d - s * r) * t + r * (1 + d) - s) /
        ((1 + r * q) * (1 - s * q + d * q ^ 2)) := by
  have hrq : 0 < 1 + r * q := by positivity
  dsimp only
  unfold directCayley
  generalize hV : 1 - s * q + d * q ^ 2 = V at hden ⊢
  field_simp [hq.ne', hrq.ne', hden.ne']
  rw [← hV]
  ring

/-- With the exact residual upper bound, a genuine early contact
lies in the required quadratic window and strictly past twice the first parameter. -/
theorem directLast_early_quadratic_of_joint_bound {q r u v w R : ℝ}
    (hq : 1 < q) (hr : 0 ≤ r) (hru : r < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (hR : 0 < R) (hJoint : directCayley r q * R ≤ q ^ 3)
    (hEq : directCayley r q * directCayley u q * R *
      ((-directCayley v q) * (-directCayley w q)) = 1) :
    let t := q - q⁻¹
    t ^ 2 - (u + v) * t + 2 * (1 + u * v) < 0 ∧ 2 * u < t := by
  have hq₀ := zero_lt_one.trans hq
  have hu := hr.trans_lt hru
  have hv := hq₀.trans hqv
  have hU : 0 < directCayley u q := div_pos (sub_pos.mpr huq) (by positivity)
  obtain ⟨hV, hV₁⟩ := directCayley_later_bound hq₀ hqv
  obtain ⟨hW, hW₁⟩ := directCayley_later_bound hq₀ (hqv.trans hvw)
  have hprod : 1 < q ^ 2 * directCayley u q * (-directCayley v q) := by
    have hRp : 0 < directCayley r q * R :=
      mul_pos (div_pos (sub_pos.mpr (hru.trans huq)) (by positivity)) hR
    have h := mul_lt_mul hW₁ hJoint hRp (inv_pos.mpr hq₀).le
    have h' : (-directCayley w q) * (directCayley r q * R) < q ^ 2 := by
      have he : q⁻¹ * q ^ 3 = q ^ 2 := by
        rw [pow_succ, mul_comm (q ^ 2) q, ← mul_assoc, inv_mul_cancel₀ hq₀.ne', one_mul]
      simpa only [he] using h
    have hh := mul_lt_mul_of_pos_right h' (mul_pos hU hV)
    nlinarith only [hh, hEq]
  have hA : 0 < 1 + u * q := by positivity
  have hB : 0 < 1 + v * q := by positivity
  have hp : (1 + u * q) * (1 + v * q) < q ^ 2 * (q - u) * (v - q) := by
    have he : q ^ 2 * directCayley u q * (-directCayley v q) =
        q ^ 2 * (q - u) * (v - q) / ((1 + u * q) * (1 + v * q)) := by
      unfold directCayley
      field_simp [hA.ne', hB.ne'] <;> ring
    rw [he] at hprod
    exact (one_lt_div (mul_pos hA hB)).mp hprod
  have hsq : q ^ 2 * ((q - q⁻¹) ^ 2 - (u + v) * (q - q⁻¹) + 2 * (1 + u * v)) =
      (1 + u * q) * (1 + v * q) - q ^ 2 * (q - u) * (v - q) := by
    field_simp [hq₀.ne']
    ring
  have hqU : 1 < q * directCayley u q := by
    have hn := mul_lt_mul_of_pos_left hV₁ (mul_pos (sq_pos_of_pos hq₀) hU)
    have he : q ^ 2 * directCayley u q * q⁻¹ = q * directCayley u q := by
      rw [pow_two]
      calc
        _ = q * directCayley u q * (q * q⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hq₀.ne', mul_one]
    exact hprod.trans (he ▸ hn)
  refine ⟨neg_of_mul_neg_right (hsq.symm ▸ sub_neg.mpr hp) (sq_nonneg _), ?_⟩
  unfold directCayley at hqU
  rw [← mul_div_assoc] at hqU
  have he := (one_lt_div hA).mp hqU
  apply lt_of_mul_lt_mul_right _ hq₀.le
  rw [sub_mul, inv_mul_cancel₀ hq₀.ne']
  linarith only [he]

end SPR.N7
