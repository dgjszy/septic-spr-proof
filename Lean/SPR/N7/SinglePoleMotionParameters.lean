import Mathlib.Tactic

/-!
# The affine single-pole motion from exact width moments

Fix the two early double contacts and the four ordinary width
coefficients. The value and the derivative at one constrain
the sum and the product of the two reference poles to a line.
The late pole stays in its open gap throughout the motion.
-/

namespace SPR.N7

/-- The coefficients in the moment relation are fixed throughout
the affine motion of the two reference poles. -/
structure SinglePoleMotionParameters where
  l : ℝ
  m : ℝ
  l_pos : 0 < l
  l_m : l < m
  m_one : m < 1
  w₀ : ℝ
  w₁ : ℝ
  w₂ : ℝ
  w₃ : ℝ
  w₀_nonneg : 0 ≤ w₀
  w₁_nonneg : 0 ≤ w₁
  w₂_nonneg : 0 ≤ w₂
  w₃_nonneg : 0 ≤ w₃
  sum_width : w₀ + w₁ + w₂ + w₃ = 1

namespace SinglePoleMotionParameters

variable (P : SinglePoleMotionParameters)

/-- The product of the two contact gaps at the surviving contact. -/
noncomputable def A : ℝ := (1 - P.l) * (1 - P.m)

/-- The coefficient of the product in the moment relation. -/
noncomputable def D : ℝ :=
  2 * (1 / (1 - P.l) + 1 / (1 - P.m)) - 1 - (P.w₁ + 2 * P.w₂ + 3 * P.w₃)

/-- The coefficient remaining after the leading width term is removed. -/
noncomputable def C : ℝ := 1 - P.A ^ 2 * P.w₃

/-- The other fixed coefficient from the two top spectral terms. -/
noncomputable def B : ℝ := P.A ^ 2 * (P.w₂ + (2 * (P.l + P.m) + 2) * P.w₃)

/-- The exact balance at the surviving contact. -/
noncomputable def balance (u v : ℝ) : ℝ :=
  P.D * (1 - u) * (1 - v) + P.C * (u + v) + P.B - 2

/-- The unique late pole when the first pole is specified. -/
noncomputable def late (u : ℝ) : ℝ := P.balance u 0 / (P.D * (1 - u) - P.C)

private theorem A_gap : 0 < P.A ∧ P.A < 1 := by
  have hl := sub_pos.mpr (P.l_m.trans P.m_one)
  have hm := sub_pos.mpr P.m_one
  refine ⟨mul_pos hl hm, ?_⟩
  unfold A
  calc
    _ < 1 * (1 - P.m) := mul_lt_mul_of_pos_right (sub_lt_self _ P.l_pos) hm
    _ < 1 := by rw [one_mul]; exact sub_lt_self _ (P.l_pos.trans P.l_m)

private theorem A_mul_bounds :
    P.A * (1 + P.l + P.m) < 1 ∧
      (1 - P.l) * (1 - P.m) ^ 2 * (1 + P.l + 2 * P.m) < 1 := by
  let L := 1 - P.l
  let M := 1 - P.m
  have hL := sub_pos.mpr (P.l_m.trans P.m_one)
  have hM := sub_pos.mpr P.m_one
  have hm := P.l_pos.trans P.l_m
  have hLp : 0 < 1 + P.l := by linarith only [P.l_pos]
  have hMp : 0 < 1 + P.m := by linarith only [hm]
  have hL₁ : L * (1 + P.l) < 1 := by
    unfold L
    nlinarith only [sq_pos_of_pos P.l_pos]
  have hM₁ : M * (1 + P.m) < 1 := by
    unfold M
    nlinarith only [sq_pos_of_pos hm]
  have hp : 0 < L * (1 + P.l) := mul_pos hL hLp
  have hq : 0 < M * (1 + P.m) := mul_pos hM hMp
  have hfirst : (L * (1 + P.l)) * (M * (1 + P.m)) < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left hp.le hL₁ hM₁.le
  have hsecond : (L * (1 + P.l)) * (M * (1 + P.m)) * (M * (1 + P.m)) < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left (mul_nonneg hp.le hq.le) hfirst hM₁.le
  constructor
  · apply lt_of_le_of_lt _ hfirst
    calc
      _ ≤ P.A * ((1 + P.l) * (1 + P.m)) := by
        apply mul_le_mul_of_nonneg_left _ P.A_gap.1.le
        nlinarith only [mul_nonneg P.l_pos.le hm.le]
      _ = _ := by unfold A L M; ring
  · apply lt_of_le_of_lt _ hsecond
    calc
      _ ≤ L * M ^ 2 * ((1 + P.l) * (1 + P.m) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL.le (sq_nonneg _))
        nlinarith only [sq_nonneg P.m, mul_nonneg P.l_pos.le (sq_nonneg P.m),
          mul_nonneg P.l_pos.le hm.le]
      _ = _ := by ring

/-- The width normalization makes the derivative of the balance with
respect to either pole strictly negative on the other pole's early gap. -/
theorem late_denominator_pos {u : ℝ} (hu : u ≤ P.m) :
    0 < P.D * (1 - u) - P.C := by
  let L := 1 - P.l
  let M := 1 - P.m
  have hL : 0 < L := sub_pos.mpr (P.l_m.trans P.m_one)
  have hM : 0 < M := sub_pos.mpr P.m_one
  have hm := P.l_pos.trans P.l_m
  have hL₁ : L < 1 := sub_lt_self _ P.l_pos
  have hM₁ : M < 1 := sub_lt_self _ hm
  have hw₃ : P.w₃ ≤ 1 := by
    linarith only [P.sum_width, P.w₀_nonneg, P.w₁_nonneg, P.w₂_nonneg]
  have hA := P.A_gap
  have hA_M : P.A ^ 2 ≤ M := by
    have hA' : P.A ≤ M := by
      unfold A
      exact mul_le_of_le_one_left hM.le hL₁.le
    have hsq : P.A ^ 2 ≤ P.A := by
      rw [pow_two]
      exact mul_le_of_le_one_right hA.1.le hA.2.le
    exact hsq.trans hA'
  have hmoment : 1 - P.w₃ ≤ 3 - (P.w₁ + 2 * P.w₂ + 3 * P.w₃) := by
    linarith only [P.sum_width, P.w₀_nonneg, P.w₁_nonneg]
  have hmixed := (mul_le_mul_of_nonneg_right hA_M (sub_nonneg.mpr hw₃)).trans
    (mul_le_mul_of_nonneg_left hmoment hM.le)
  have hvertex : 0 < M * (2 / L + 2 / M - 4) - 1 + P.A ^ 2 := by
    have hAs : P.A = L * M := rfl
    rw [hAs]
    have hx : 0 < 2 / L - (1 + L) * M := by
      have h₁ : (1 + L) * M < 2 := by
        calc
          _ < (1 + L) * 1 := mul_lt_mul_of_pos_left hM₁ (by linarith only [hL])
          _ < _ := by rw [mul_one]; linarith only [hL₁]
      have h₂ : 2 ≤ 2 / L := by
        apply (le_div_iff₀ hL).mpr
        linarith only [hL₁]
      exact sub_pos.mpr (h₁.trans_le h₂)
    calc
      _ = (1 - M) ^ 2 + M * (1 - L) * (2 / L - (1 + L) * M) := by
        field_simp [hL.ne', hM.ne']
        ring
      _ > 0 := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos hM (sub_pos.mpr hL₁)) hx)
  have hbase : 0 < P.D * M - P.C := by
    unfold D C
    change 0 < (2 * (1 / L + 1 / M) - 1 - _) * M - (1 - _)
    simp only [div_eq_mul_inv, one_mul] at hvertex ⊢
    nlinarith only [hvertex, hmixed]
  have hD : 0 < P.D := by
    have hC : 0 < P.C := by
      unfold C
      have ht := mul_le_mul_of_nonneg_left hw₃ (sq_nonneg P.A)
      have hsq := (sq_lt_sq₀ hA.1.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hA.2
      nlinarith only [ht, hsq]
    have h := add_pos hbase hC
    exact pos_of_mul_pos_left (by linarith only [h] : 0 < P.D * M) hM.le
  have hstep := mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1) hD.le
  exact hbase.trans_le (sub_le_sub_right hstep _)

private theorem balance_at_middle : 0 < P.balance P.l P.m := by
  let L := 1 - P.l
  let M := 1 - P.m
  let a := P.A
  have hL : 0 < L := sub_pos.mpr (P.l_m.trans P.m_one)
  have hM : 0 < M := sub_pos.mpr P.m_one
  have ha := P.A_gap
  have hALM : a = L * M := rfl
  have hsmall : a * (P.l + P.m + 1) < 1 := by
    have h := P.A_mul_bounds.1
    linarith only [h]
  let n₂ := a - a ^ 2 * (P.l + P.m + 1)
  let n₁ := n₂ + (a - a ^ 2)
  let n₀ := n₁ + a
  have hn₂ : 0 < n₂ := by
    unfold n₂
    nlinarith only [mul_pos ha.1 (sub_pos.mpr hsmall)]
  have hA₂ : 0 < a - a ^ 2 := by nlinarith only [mul_pos ha.1 (sub_pos.mpr ha.2)]
  have hn₁ : 0 < n₁ := add_pos hn₂ hA₂
  have hn₀ : 0 < n₀ := add_pos hn₁ ha.1
  have hform : P.balance P.l P.m =
      (1 - a) * (L * (1 - M) ^ 2 + M * (1 - L) ^ 2) +
        P.w₀ * n₀ + P.w₁ * n₁ + P.w₂ * n₂ := by
    unfold balance D C B n₀ n₁ n₂
    change (2 * (1 / L + 1 / M) - 1 - (P.w₁ + 2 * P.w₂ + 3 * P.w₃)) * L * M +
       (1 - a ^ 2 * P.w₃) * (P.l + P.m) +
        a ^ 2 * (P.w₂ + (2 * (P.l + P.m) + 2) * P.w₃) - 2 = _
    have he₀ : P.l = 1 - L := by unfold L; ring
    have he₁ : P.m = 1 - M := by unfold M; ring
    rw [he₀, he₁, hALM, show P.w₃ = 1 - P.w₀ - P.w₁ - P.w₂ by linarith only [P.sum_width]]
    field_simp [hL.ne', hM.ne']
    ring
  rw [hform]
  have hsmallL : 0 < 1 - L := by
    unfold L
    linarith only [P.l_pos]
  have hMM : 0 < M * (1 - L) ^ 2 := mul_pos hM (sq_pos_of_pos hsmallL)
  have hp : 0 < (1 - a) * (L * (1 - M) ^ 2 + M * (1 - L) ^ 2) :=
    mul_pos (sub_pos.mpr ha.2) (add_pos_of_nonneg_of_pos (mul_nonneg hL.le (sq_nonneg _)) hMM)
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp (mul_nonneg P.w₀_nonneg hn₀.le))
      (mul_nonneg P.w₁_nonneg hn₁.le)) (mul_nonneg P.w₂_nonneg hn₂.le)

private theorem balance_at_one : P.balance P.l 1 < 0 := by
  let L := 1 - P.l
  let M := 1 - P.m
  have hL : 0 < L := sub_pos.mpr (P.l_m.trans P.m_one)
  have hM : 0 < M := sub_pos.mpr P.m_one
  have hm := P.l_pos.trans P.l_m
  let k := 1 + P.l + 2 * P.m
  have hk : 1 ≤ k := by unfold k; linarith only [P.l_pos, hm]
  have hPrice : P.w₂ + k * P.w₃ ≤ k := by
    have h₁ := mul_le_mul_of_nonneg_right hk P.w₂_nonneg
    have h₂ := mul_le_mul_of_nonneg_left
      (show P.w₂ + P.w₃ ≤ 1 by linarith only [P.sum_width, P.w₀_nonneg, P.w₁_nonneg])
      (zero_le_one.trans hk)
    nlinarith only [h₁, h₂]
  have hbound : L * M ^ 2 * (P.w₂ + k * P.w₃) < 1 :=
    (mul_le_mul_of_nonneg_left hPrice (mul_nonneg hL.le (sq_nonneg M))).trans_lt P.A_mul_bounds.2
  have hform : P.balance P.l 1 = L * (L * M ^ 2 * (P.w₂ + k * P.w₃) - 1) := by
    unfold balance B C A L M k
    ring
  rw [hform]
  exact mul_neg_of_pos_of_neg hL (sub_neg.mpr hbound)

/-- Throughout the early motion the second pole is strictly between
the last early contact and the surviving contact. -/
theorem late_mem {u : ℝ} (hu : u ≤ P.l) : P.m < P.late u ∧ P.late u < 1 := by
  have hN := P.late_denominator_pos (hu.trans P.l_m.le)
  have hNm := P.late_denominator_pos (le_refl P.m)
  have hX : 0 < P.balance u P.m := by
    have hd : P.balance u P.m - P.balance P.l P.m =
        (P.l - u) * (P.D * (1 - P.m) - P.C) := by unfold balance; ring
    have h := mul_nonneg (sub_nonneg.mpr hu) hNm.le
    linarith only [hd, h, P.balance_at_middle]
  have hC : 0 < P.C := by
    have hA := P.A_gap
    have hw := show P.w₃ ≤ 1 by
      linarith only [P.sum_width, P.w₀_nonneg, P.w₁_nonneg, P.w₂_nonneg]
    have ht := mul_le_mul_of_nonneg_left hw (sq_nonneg P.A)
    have hsq := (sq_lt_sq₀ hA.1.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hA.2
    unfold C
    nlinarith only [ht, hsq]
  have hY : P.balance u 1 < 0 := by
    have hd : P.balance P.l 1 - P.balance u 1 = (P.l - u) * P.C := by
      unfold balance
      ring
    have h := mul_nonneg (sub_nonneg.mpr hu) hC.le
    linarith only [hd, h, P.balance_at_one]
  have hline (v : ℝ) : P.balance u v = P.balance u 0 - (P.D * (1 - u) - P.C) * v := by
    unfold balance
    ring
  unfold late
  constructor
  · apply (lt_div_iff₀ hN).mpr
    rw [hline] at hX
    linarith only [hX]
  · apply (div_lt_iff₀ hN).mpr
    rw [hline] at hY
    linarith only [hY]

/-- The constructed late pole satisfies the value-and-derivative balance. -/
theorem balance_late {u : ℝ} (hu : u ≤ P.l) : P.balance u (P.late u) = 0 := by
  have h := P.late_denominator_pos (hu.trans P.l_m.le)
  unfold late
  have he : P.balance u (P.balance u 0 / (P.D * (1 - u) - P.C)) =
      P.balance u 0 - (P.D * (1 - u) - P.C) * (P.balance u 0 / (P.D * (1 - u) - P.C)) := by
    conv_lhs => unfold balance
    conv_rhs => unfold balance
    ring
  rw [he]
  field_simp [h.ne']
  ring

end SinglePoleMotionParameters

end SPR.N7
