import SPR.N7.DirectResidualCapUpper

/-!
# The late cap is a single increasing ordinary quadratic

The reflected Cayley product retains the same numerator and
denominator. After the missing ordinary coefficient is used,
the competitive cap difference has an exact quadratic profile
in the original physical squared-frequency variable.
-/

namespace SPR.N7

/-- Two symmetric products of the real and conjugate Cayley factors. -/
noncomputable def directCapPairValues (r h d s x : ℝ) : ℝ × ℝ :=
  let a := (1 + r * h) / 2
  let b := (1 - r * h) * x / 2 - r - h
  let c := (1 + d) / 2
  let e := (1 - d) * x / 2 + s
  (a * c * (x ^ 2 + 4) + b * e, a * e + b * c)

/-- The cleared late cap quadratic in its physical frequency. -/
noncomputable def directCapProfile (A r h d s t : ℝ) : ℝ :=
  let p := r * h * d
  let R := directCapPairValues r h d s (t - A)
  (1 + p) * R.1 - (1 - p) * t * R.2

set_option maxHeartbeats 2500000 in
/-- The exact linear coefficient that vanishes after the ordinary
quadratic-width equation is imposed. -/
theorem directCapProfile_expand {r h d s t : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hs : (1 - d) * s = d * ((r⁻¹ - r) - 3 * (h⁻¹ - h))) :
    let A := h⁻¹ - h
    let p := r * h * d
    directCapProfile A r h d s t - directCapProfile A r h d s 0 =
      2 * p * t ^ 2 - A * (1 - p) ^ 2 / 2 * t := by
  dsimp only
  unfold directCapProfile directCapPairValues
  have hwidth_eq : r * h * ((1 - d) * s - d * ((r⁻¹ - r) - 3 * (h⁻¹ - h))) = 0 := by
    rw [hs, sub_self, mul_zero]
  field_simp [hr.ne', hh.ne'] at hwidth_eq ⊢
  linear_combination (-4 * h ^ 2 * t) * hwidth_eq

/-- Both halves of the true Cayley product are read from a
shared symmetric expression at exactly the same parameter. -/
theorem directCap_pair_readings {q r h d s : ℝ} (hq : 0 < q) :
    let x := q - q⁻¹
    let φ := q + q⁻¹
    let R := directCapPairValues r h d s x
    (q - r) * (q - h) * (q ^ 2 + s * q + d) = q ^ 2 * (R.1 + R.2 * φ) ∧
    (1 + r * q) * (1 + h * q) * (1 - s * q + d * q ^ 2) = q ^ 2 * (R.1 - R.2 * φ) := by
  dsimp only
  unfold directCapPairValues
  constructor <;> field_simp [hq.ne'] <;> ring

/-- The cap numerator and denominator have a common positive
sheet parameter and opposite signs on the same amplitude term. -/
theorem directCap_pair_caps {q A p : ℝ} (hq : 0 < q) :
    let t := lastWordCayleyFrequency A q
    let φ := q + q⁻¹
    directCapNumerator A p q = q * ((1 - p) * t - (1 + p) * φ) ∧
      directCapDenominator A p q = q * ((1 - p) * t + (1 + p) * φ) := by
  dsimp only
  unfold directCapNumerator directCapDenominator lastWordCayleyFrequency
  constructor <;> field_simp [hq.ne'] <;> ring

/-- The exact numerator of one minus the true cap ratio is a
positive sheet factor times the single ordinary quadratic. -/
theorem directCap_profile_gap {q A r h d s : ℝ} (hq : 0 < q) :
    let p := r * h * d
    let U := (q - r) * (q - h) * (q ^ 2 + s * q + d)
    let V := (1 + r * q) * (1 + h * q) * (1 - s * q + d * q ^ 2)
    directCapDenominator A p q * V - directCapNumerator A p q * U =
      2 * q ^ 2 * (q ^ 2 + 1) * directCapProfile A r h d s (lastWordCayleyFrequency A q) := by
  dsimp only
  obtain ⟨hU, hV⟩ := directCap_pair_readings (r := r) (h := h) (d := d) (s := s) hq
  obtain ⟨hN, hD⟩ := directCap_pair_caps (A := A) (p := r * h * d) hq
  rw [hU, hV, hN, hD]
  unfold directCapProfile
  have hx : lastWordCayleyFrequency A q - A = q - q⁻¹ := by unfold lastWordCayleyFrequency; ring
  rw [hx]
  have hscalar (q p t M N : ℝ) (hq : q ≠ 0) :
      q * ((1 - p) * t + (1 + p) * (q + q⁻¹)) * (q ^ 2 * (M - N * (q + q⁻¹))) -
        q * ((1 - p) * t - (1 + p) * (q + q⁻¹)) * (q ^ 2 * (M + N * (q + q⁻¹))) =
      2 * q ^ 2 * (q ^ 2 + 1) * ((1 + p) * M - (1 - p) * t * N) := by
    field_simp [hq]
    ring
  exact hscalar q (r * h * d) (lastWordCayleyFrequency A q)
    (directCapPairValues r h d s (q - q⁻¹)).1
    (directCapPairValues r h d s (q - q⁻¹)).2 hq.ne'

/-- The smaller root of the positive numerator window is strictly
beyond the frequency at which the ordinary quadratic increases. -/
theorem directCap_left_edge {A p q : ℝ}
    (hA : 0 < A) (hp : 0 < p) (hp₁ : p < 1) (hq : 0 < q)
    (hn : 0 < directCapNumerator A p q) :
    ∃ q₀ > 0, q₀ < q ∧ directCapNumerator A p q₀ = 0 ∧
      A / 2 < lastWordCayleyFrequency A q₀ := by
  let α := A * (1 - p)
  let Δ := α ^ 2 - 16 * p
  let w := Real.sqrt Δ
  let q₀ := 4 / (α + w)
  let q₁ := (α + w) / (4 * p)
  have hα : 0 < α := mul_pos hA (sub_pos.mpr hp₁)
  have hα₂ : 16 * p < α ^ 2 := by
    unfold α
    rw [mul_pow]
    exact directCap_numerator_discriminant hp hn
  have hΔ : 0 < Δ := sub_pos.mpr hα₂
  have hw : 0 < w := Real.sqrt_pos.mpr hΔ
  have hw₂ : w ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hwα : w < α := (sq_lt_sq₀ hw.le hα.le).mp (hw₂.symm ▸ sub_lt_self _ (by positivity))
  have hαw : 0 < α + w := add_pos hα hw
  have hq₀ : 0 < q₀ := div_pos (by norm_num) hαw
  have hq₀' : q₀ = (α - w) / (4 * p) := by
    unfold q₀
    field_simp [hp.ne', hαw.ne']
    unfold Δ at hw₂
    linear_combination hw₂
  have hq₀₁ : q₀ < q₁ := by
    rw [hq₀']
    exact div_lt_div_of_pos_right (by linarith only [hw]) (by positivity)
  have hpoly (x : ℝ) : directCapNumerator A p x = -(2 * p) * ((x - q₀) * (x - q₁)) := by
    rw [hq₀']
    unfold directCapNumerator q₁
    change α * x - 2 * p * x ^ 2 - 2 = _
    field_simp [hp.ne']
    unfold Δ at hw₂
    linear_combination -2 * hw₂
  have hleft : q₀ < q := by
    by_contra! hg
    have hp0 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hg) (sub_nonpos.mpr (hg.trans hq₀₁.le))
    have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ 2 * p)) hp0
    rw [hpoly] at hn
    exact h.not_gt hn
  refine ⟨q₀, hq₀, hleft, by simp [hpoly], ?_⟩
  have hαA : α < A := by
    unfold α
    simpa only [mul_one] using mul_lt_mul_of_pos_left (sub_lt_self 1 hp) hA
  have hsmall : 2 / A < q₀ := by
    unfold q₀
    apply (div_lt_div_iff₀ hA hαw).mpr
    linarith only [hαA, hwα]
  have hT := lastWordCayleyFrequency_strictMono A (div_pos (by norm_num) hA) hq₀ hsmall
  have he : lastWordCayleyFrequency A (2 / A) = A / 2 + 2 / A := by
    unfold lastWordCayleyFrequency
    field_simp [hA.ne']
    ring
  rw [he] at hT
  exact (lt_add_of_pos_right _ (div_pos (by norm_num) hA)).trans hT

end SPR.N7
