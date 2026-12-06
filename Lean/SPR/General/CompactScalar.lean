import SPR.General.CompactRows

/-!
# Scalar polynomial tests on the compactified frequency axis

A polynomial in the compact coordinate pulls back to a polynomial in
squared frequency after multiplication by the fixed homogenizing factor.
The physical end evaluations become the constant and highest coefficients.
-/

namespace SPR.General

open Polynomial

noncomputable section

/-- Homogeneous evaluation on the compactified squared-frequency axis. -/
def compactScalarEval (m : ℕ) (p : ℝ[X]) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), p.coeff k * u ^ k * (1 - u) ^ (m - k)

/-- The ordinary polynomial in the compact coordinate underlying homogeneous evaluation. -/
def compactScalarPolynomial (m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (p.coeff k) * X ^ k * (1 - X) ^ (m - k)

@[simp] theorem eval_compactScalarPolynomial (m : ℕ) (p : ℝ[X]) (u : ℝ) :
    (compactScalarPolynomial m p).eval u = compactScalarEval m p u := by
  simp [compactScalarPolynomial, compactScalarEval, eval_finsetSum]

theorem compactScalarPolynomial_degree_le (m : ℕ) (p : ℝ[X]) :
    (compactScalarPolynomial m p).natDegree ≤ m := by
  have h₁ : (1 - X : ℝ[X]).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (1 : ℝ[X]) X
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : ((1 - X : ℝ[X]) ^ (m - k)).natDegree ≤ m - k :=
    (natDegree_pow_le ..).trans (by simpa using Nat.mul_le_mul_left (m - k) h₁)
  apply (natDegree_mul_le ..).trans
  have hleft : (C (p.coeff k) * X ^ k).natDegree ≤ k :=
    (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow])
  exact (Nat.add_le_add hleft hpow).trans_eq (Nat.add_sub_of_le hkm)

@[simp] theorem compactScalarEval_zero (m : ℕ) (p : ℝ[X]) :
    compactScalarEval m p 0 = p.coeff 0 := by
  rw [compactScalarEval, Finset.sum_range_succ']
  simp

@[simp] theorem compactScalarEval_one (m : ℕ) (p : ℝ[X]) :
    compactScalarEval m p 1 = p.coeff m := by
  rw [compactScalarEval, Finset.sum_range_succ]
  have h : ∑ k ∈ Finset.range m, p.coeff k * (1 : ℝ) ^ k * (1 - 1) ^ (m - k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [h]
  simp

/-- The compact evaluation equals physical evaluation divided by the
positive normalization factor. -/
theorem compactScalarEval_at_physical {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    compactScalarEval m p (t / (1 + t)) = p.eval t / (1 + t) ^ m := by
  unfold compactScalarEval
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_div]
  have hsub : 1 - t / (1 + t) = 1 / (1 + t) := by
    field_simp
    ring
  apply Finset.sum_congr rfl
  intro k hk
  rw [hsub, div_pow, div_pow, one_pow, mul_assoc, div_mul_div_comm, mul_one, mul_div_assoc,
    ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

/-- Pull back an ordinary scalar test through (u=t/(1+t)), using a
homogenizing factor of degree `m`. -/
def compactPullback (m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (p.coeff k) * (X ^ k * (X + C 1) ^ (m - k))

private theorem compactPullback_term_degree (m k : ℕ) (hk : k ≤ m) :
    (X ^ k * ((X : ℝ[X]) + C 1) ^ (m - k)).natDegree = m := by
  have h₁ : (X ^ k : ℝ[X]).Monic := monic_X.pow _
  have h₂ : (((X : ℝ[X]) + C 1) ^ (m - k)).Monic := (monic_X_add_C _).pow _
  rw [natDegree_mul h₁.ne_zero h₂.ne_zero, natDegree_X_pow,
    natDegree_pow, natDegree_X_add_C, mul_one, Nat.add_sub_of_le hk]

/-- The pullback has degree at most its homogenizing degree. -/
theorem compactPullback_degree_le (m : ℕ) (p : ℝ[X]) :
    (compactPullback m p).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_le _ _).trans
    (compactPullback_term_degree m k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).le

/-- At every nonnegative squared frequency, the scalar pullback has exactly
the evaluation at the physical compactified coordinate. -/
theorem eval_compactPullback {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) {t : ℝ}
    (ht : 0 ≤ t) :
    (compactPullback m p).eval t / (1 + t) ^ m = p.eval (t / (1 + t)) := by
  have ht' : 1 + t ≠ 0 := by positivity
  rw [compactPullback, eval_finsetSum,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, div_pow]
  have hpow : (1 + t) ^ m = (1 + t) ^ k * (1 + t) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [add_comm t 1, hpow]
  field_simp

/-- The zero-frequency functional on the pullback is evaluation at zero. -/
theorem compactPullback_coeff_zero {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (compactPullback m p).coeff 0 = p.eval 0 := by
  rw [coeff_zero_eq_eval_zero]
  simpa only [add_zero, one_pow, div_one, zero_div] using
    eval_compactPullback hp (t := 0) le_rfl

private theorem compactPullback_term_top (m k : ℕ) (hk : k ≤ m) :
    (X ^ k * ((X : ℝ[X]) + C 1) ^ (m - k)).coeff m = 1 := by
  have h : (X ^ k * ((X : ℝ[X]) + C 1) ^ (m - k)).Monic :=
    (monic_X.pow _).mul ((monic_X_add_C _).pow _)
  have hl := h.leadingCoeff
  rwa [leadingCoeff, compactPullback_term_degree m k hk] at hl

/-- The infinite-frequency functional on the pullback is evaluation at one. -/
theorem compactPullback_coeff_top {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (compactPullback m p).coeff m = p.eval 1 := by
  rw [compactPullback, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_C_mul, compactPullback_term_top m k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
    one_pow]

/-- Pullback followed by compact evaluation gives every degree-bounded
test at every compactified coordinate, including the two physical ends. -/
theorem compactScalarEval_pullback {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    compactScalarEval m (compactPullback m p) u = p.eval u := by
  rcases eq_or_lt_of_le hu.1 with h | h
  · rw [← h, compactScalarEval_zero, compactPullback_coeff_zero hp]
  rcases eq_or_lt_of_le hu.2 with hu₁ | hu₁
  · rw [hu₁, compactScalarEval_one, compactPullback_coeff_top hp]
  let t := u / (1 - u)
  have ht : 0 ≤ t := div_nonneg h.le (sub_nonneg.mpr hu.2)
  have htu : t / (1 + t) = u := by
    dsimp [t]
    have hd : 1 - u ≠ 0 := sub_ne_zero.mpr hu₁.ne.symm
    have hden : 1 + u / (1 - u) = 1 / (1 - u) := by
      apply (eq_div_iff hd).2
      field_simp
      ring
    rw [hden]
    field_simp
  rw [← htu, compactScalarEval_at_physical (compactPullback_degree_le _ _) ht,
    eval_compactPullback hp ht]

end

end SPR.General
