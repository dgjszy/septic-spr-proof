import Mathlib.Tactic

/-!
# The rational fee on the large first-two-pole-product interval

Reciprocal and squared reciprocal expressions satisfy the two-point
convex inequalities by exact algebra. They give the required
concavity of the late distance fee without differentiating at endpoints.
-/

namespace SPR.N7

/-- The two convex reciprocal estimates from their exact gap identities. -/
theorem lastWord_reciprocal_convex {a b l m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ l) (hm : 0 ≤ m) (hSum : l + m = 1) :
    let w := l * a + m * b
    w⁻¹ ≤ l * a⁻¹ + m * b⁻¹ ∧
      w⁻¹ ^ 2 ≤ l * (a⁻¹ ^ 2) + m * (b⁻¹ ^ 2) := by
  let w := l * a + m * b
  have hw : 0 < w := by
    have h : min a b ≤ w := by
      have hp := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) hl)
        (mul_le_mul_of_nonneg_left (min_le_right a b) hm)
      rwa [← add_mul, hSum, one_mul] at hp
    exact (lt_min ha hb).trans_le h
  have h₁ : w⁻¹ ≤ l * a⁻¹ + m * b⁻¹ := by
    rw [← one_div]
    apply (div_le_iff₀ hw).mpr
    have he : (l * a⁻¹ + m * b⁻¹) * w - 1 = l * m * (a - b) ^ 2 / (a * b) := by
      unfold w
      field_simp [ha.ne', hb.ne']
      linear_combination a * b * (l + m + 1) * hSum
    have hp := div_nonneg (mul_nonneg (mul_nonneg hl hm) (sq_nonneg (a - b))) (mul_pos ha hb).le
    linarith only [he, hp]
  have hw₀ : 0 ≤ w⁻¹ := (inv_pos.mpr hw).le
  have hSq := (sq_le_sq₀ hw₀ (hw₀.trans h₁)).mpr h₁
  refine ⟨h₁, hSq.trans ?_⟩
  nlinarith only [mul_nonneg (mul_nonneg hl hm) (sq_nonneg (a⁻¹ - b⁻¹)),
    congrArg (fun x : ℝ ↦ x * (l * (a⁻¹ ^ 2) + m * (b⁻¹ ^ 2))) hSum]

/-- The ordinary large-product fee has a concave rational form and
therefore its two endpoint bounds give the whole interval. -/
theorem directLast_large_product_fee_of_ends {r δ C v k : ℝ}
    (hr : 0 < r) (hv : r < v) (hv₁ : v < 1) (hvk : v ≤ k) (hk₁ : k ≤ 1)
    (hC : 0 ≤ C * δ) (hC₁ : C * δ ≤ 1) :
    let F (t : ℝ) :=
      (2 * t - t ^ 2 - r) * (1 + r / t) ^ 2 -
        C * δ * (1 - t ^ 2) * (t + r) / (t - r)
    F v ≥ δ * (2 * (1 - r) + δ) → F 1 ≥ δ * (2 * (1 - r) + δ) →
      F k ≥ δ * (2 * (1 - r) + δ) := by
  let F (t : ℝ) :=
    (2 * t - t ^ 2 - r) * (1 + r / t) ^ 2 -
      C * δ * (1 - t ^ 2) * (t + r) / (t - r)
  let G (t : ℝ) :=
    -(1 - C * δ) * t ^ 2 + 2 * (1 - r + C * δ * r) * t + 3 * r - r ^ 2 -
      C * δ * (1 - 2 * r ^ 2) - r ^ 3 * (t⁻¹ ^ 2) -
      (2 * (C * δ) * r * (1 - r ^ 2)) * (t - r)⁻¹
  let l := (1 - k) / (1 - v)
  let m := (k - v) / (1 - v)
  have h₁ := sub_pos.mpr hv₁
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hk₁) h₁.le
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hvk) h₁.le
  have hSum : l + m = 1 := by
    unfold l m
    rw [← add_div]
    field_simp [h₁.ne']
    ring
  have hMix : l * v + m * 1 = k := by unfold l m; field_simp [h₁.ne']; ring
  have hShift : l * (v - r) + m * (1 - r) = k - r := by
    linear_combination hMix - r * hSum
  have hDiff : 0 < 1 - r := sub_pos.mpr (hv.trans hv₁)
  obtain ⟨_, hInv⟩ := lastWord_reciprocal_convex (hr.trans hv) zero_lt_one hl hm hSum
  obtain ⟨hShiftInv, _⟩ := lastWord_reciprocal_convex (sub_pos.mpr hv) hDiff hl hm hSum
  rw [hMix] at hInv
  rw [hShift] at hShiftInv
  have hSq : k ^ 2 ≤ l * v ^ 2 + m * 1 ^ 2 := by
    have hp := mul_nonneg (mul_nonneg hl hm) (sq_nonneg (v - 1))
    rw [← hMix]
    nlinarith only [hp, congrArg (fun x : ℝ ↦ x * (l * v ^ 2 + m * 1 ^ 2)) hSum]
  have hG (t : ℝ) (ht : r < t) : F t = G t := by
    unfold F G
    field_simp [(hr.trans ht).ne', (sub_pos.mpr ht).ne'] <;> ring
  have hConcave : l * G v + m * G 1 ≤ G k := by
    have hr₁ : r < 1 := hv.trans hv₁
    have hB : 0 ≤ 2 * (C * δ) * r * (1 - r ^ 2) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hr.le)
        (sub_nonneg.mpr (by simpa only [one_pow] using (sq_le_sq₀ hr.le zero_le_one).mpr hr₁.le))
    have hP₁ := mul_le_mul_of_nonneg_left hSq (sub_nonneg.mpr hC₁)
    have hP₂ := mul_le_mul_of_nonneg_left hInv (pow_nonneg hr.le 3)
    have hP₃ := mul_le_mul_of_nonneg_left hShiftInv hB
    have hP₄ := congrArg (fun t : ℝ ↦ 2 * (1 - r + C * δ * r) * t) hMix
    have hP₅ := congrArg (fun t : ℝ ↦ (3 * r - r ^ 2 - C * δ * (1 - 2 * r ^ 2)) * t) hSum
    unfold G
    linarith only [hP₁, hP₂, hP₃, hP₄, hP₅]
  change F v ≥ _ → F 1 ≥ _ → F k ≥ _
  intro hFv hF₁
  rw [← hG v hv, ← hG 1 (hv.trans hv₁), ← hG k (hv.trans_le hvk)] at hConcave
  have h := add_le_add (mul_le_mul_of_nonneg_left hFv hl) (mul_le_mul_of_nonneg_left hF₁ hm)
  rw [← add_mul, hSum, one_mul] at h
  exact h.trans hConcave

end SPR.N7
