import SPR.N7.EndpointCertificate.BernsteinDenseCaches

/-!
# Exact integer polynomial composition with half-affine coordinates

Replacing one coordinate by `(offset + sign * x) / 2` is an
integer linear map after multiplying by a common power of two.
Two independent maps suffice for all seven local price charts.
-/

namespace SPR.N7.EndpointCertificate

/-- The integer matrix entry for the half-affine power substitution. -/
def affineHalfEntry (n : ℕ) (offset sign : ℤ) (d j : ℕ) : ℤ :=
  (d.choose j : ℤ) * sign ^ j * offset ^ (d - j) * 2 ^ (n - d)

/-- The exact evaluation of a single transformed ordinary power. -/
theorem affineHalfEntry_eval {n d : ℕ} (hd : d ≤ n) (offset sign : ℤ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (affineHalfEntry n offset sign d j : ℝ) * x ^ j =
      2 ^ n * (((offset : ℝ) + (sign : ℝ) * x) / 2) ^ d := by
  have hpad : ∑ j ∈ Finset.range (n + 1), (affineHalfEntry n offset sign d j : ℝ) * x ^ j =
      ∑ j ∈ Finset.range (d + 1), (affineHalfEntry n offset sign d j : ℝ) * x ^ j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) ?_ |>.symm
    intro j _ hj
    have hj' : d < j := by have := mt Finset.mem_range.mpr hj; omega
    simp [affineHalfEntry, Nat.choose_eq_zero_of_lt hj']
  rw [hpad]
  have he : (2 : ℝ) ^ n = 2 ^ (n - d) * 2 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [he, div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]
  rw [add_comm (offset : ℝ), add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [affineHalfEntry, Int.cast_mul, Int.cast_pow, mul_pow]
  ring

/-- Integer coefficients of an affine substitution on the first coordinate. -/
def affineHalfFirst (n : ℕ) (offset sign : ℤ) (p : Index → ℤ) (i : Index) : ℤ :=
  ((List.range (n + 1)).map fun d ↦
    p (d, i.2) * affineHalfEntry n offset sign d i.1).sum

/-- Integer coefficients of an affine substitution on the second coordinate. -/
def affineHalfSecond (n : ℕ) (offset sign : ℤ) (p : Index → ℤ) (i : Index) : ℤ :=
  ((List.range (n + 1)).map fun d ↦
    p (i.1, d, i.2.2) * affineHalfEntry n offset sign d i.2.1).sum

/-- Interpret an integer power table on the declared finite ranges. -/
noncomputable def integerTensorEval (deg : Index) (p : Index → ℤ) (x y z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.2.1 + 1),
    ∑ k ∈ Finset.range (deg.2.2 + 1), (p (i, j, k) : ℝ) * PowerBasis.power x y z (i, j, k)

private theorem chartListRangeSum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem chart_sum_four (a b c d : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l =
      ∑ l ∈ d, ∑ j ∈ b, ∑ k ∈ c, ∑ i ∈ a, f i j k l := by
  calc
    _ = ∑ i ∈ a, ∑ j ∈ b, ∑ l ∈ d, ∑ k ∈ c, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i ∈ a, ∑ l ∈ d, ∑ j ∈ b, ∑ k ∈ c, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ l ∈ d, ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, f i j k l := Finset.sum_comm
    _ = ∑ l ∈ d, ∑ j ∈ b, ∑ i ∈ a, ∑ k ∈ c, f i j k l := by
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm

/-- The first affine substitution has the exact same positive scale. -/
theorem affineHalfFirst_eval (deg : Index) (offset sign : ℤ) (p : Index → ℤ) (x y z : ℝ) :
    integerTensorEval deg (affineHalfFirst deg.1 offset sign p) x y z =
      2 ^ deg.1 * integerTensorEval deg p (((offset : ℝ) + (sign : ℝ) * x) / 2) y z := by
  simp only [integerTensorEval, affineHalfFirst, chartListRangeSum, Int.cast_sum, Int.cast_mul,
    PowerBasis.power, Finset.sum_mul, Finset.mul_sum]
  rw [chart_sum_four]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have hc := affineHalfEntry_eval (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) offset sign x
  calc
    _ = ((p (d, j, k) : ℤ) : ℝ) * y ^ j * z ^ k *
        ∑ i ∈ Finset.range (deg.1 + 1), (affineHalfEntry deg.1 offset sign d i : ℝ) * x ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hc]; ring

/-- The second affine substitution is the first coordinate formula
with the first and second coordinates exchanged. -/
theorem affineHalfSecond_eval (deg : Index) (offset sign : ℤ) (p : Index → ℤ) (x y z : ℝ) :
    integerTensorEval deg (affineHalfSecond deg.2.1 offset sign p) x y z =
      2 ^ deg.2.1 * integerTensorEval deg p x (((offset : ℝ) + (sign : ℝ) * y) / 2) z := by
  have hswap (f : Index → ℤ) (b c : ℝ) :
      integerTensorEval (deg.2.1, deg.1, deg.2.2) (fun i ↦ f (i.2.1, i.1, i.2.2)) c b z =
        integerTensorEval deg f b c z := by
    unfold integerTensorEval
    rw [Finset.sum_comm (s := Finset.range (deg.2.1 + 1)) (t := Finset.range (deg.1 + 1))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [PowerBasis.power]
    ring
  have h := affineHalfFirst_eval (deg.2.1, deg.1, deg.2.2) offset sign
    (fun i ↦ p (i.2.1, i.1, i.2.2)) y x z
  change integerTensorEval _ (fun i ↦ affineHalfSecond deg.2.1 offset sign p (i.2.1, i.1, i.2.2))
    y x z = _ at h
  rw [hswap, hswap] at h
  exact h

end SPR.N7.EndpointCertificate
