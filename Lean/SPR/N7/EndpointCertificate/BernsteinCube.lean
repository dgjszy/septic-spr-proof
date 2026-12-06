import SPR.N7.EndpointCertificate.PowerBasis

/-!
# Exact Bernstein evaluation on the endpoint cube

Each coordinate change expands a power by the binomial theorem and merges
equal indices. Its soundness uses arbitrary weights in the other two
coordinates. Positive corner coefficients of a nonnegative net give
strict positivity on the closed cube.
-/

namespace SPR.N7.EndpointCertificate

/-- One coordinate of a trivariate expansion. -/
inductive Axis
  | first | second | third

/-- Read the chosen coordinate of a monomial. -/
def Axis.get : Axis → Index → ℕ
  | .first, i => i.1
  | .second, i => i.2.1
  | .third, i => i.2.2

/-- Replace the chosen coordinate of a monomial. -/
def Axis.set : Axis → Index → ℕ → Index
  | .first, i, j => (j, i.2.1, i.2.2)
  | .second, i, j => (i.1, j, i.2.2)
  | .third, i, j => (i.1, i.2.1, j)

@[simp] theorem Axis.get_set (a : Axis) (i : Index) (j : ℕ) : a.get (a.set i j) = j := by
  cases a <;> rfl

/-- Unnormalized Bernstein weight of index `j` in degree `n`. -/
def weight (n j : ℕ) (x : ℝ) : ℝ := x ^ j * (1 - x) ^ (n - j)

/-- Integer control value of the monomial `x ^ i` in degree `n`.
The factorial formula avoids branching Pascal recursion during exact checking. -/
def monomialControl (n i j : ℕ) : ℕ :=
  if i ≤ j then (n - i).descFactorial (j - i) / (j - i).factorial else 0

private theorem monomialControl_eq_choose (n i j : ℕ) :
    monomialControl n i j = if i ≤ j then (n - i).choose (j - i) else 0 := by
  simp only [monomialControl, Nat.choose_eq_descFactorial_div_factorial]

/-- The exact monomial-to-control-net change of basis follows from the
binomial expansion of `(x + (1 - x)) ^ (n - i)`. -/
theorem monomial_eq_control_sum {n i : ℕ} (hi : i ≤ n) (x : ℝ) :
    x ^ i = ∑ j ∈ Finset.range (n + 1), (monomialControl n i j : ℝ) * weight n j x := by
  let g (j : ℕ) := (monomialControl n i j : ℝ) * weight n j x
  have hg : ∑ j ∈ Finset.range i, g j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji := Finset.mem_range.mp hj
    simp [g, monomialControl_eq_choose, not_le_of_gt hji]
  change x ^ i = ∑ j ∈ Finset.range (n + 1), g j
  rw [show n + 1 = i + (n - i + 1) by omega, Finset.sum_range_add, hg, zero_add]
  calc
    x ^ i = x ^ i * (x + (1 - x)) ^ (n - i) := by
      rw [show x + (1 - x) = 1 by ring]
      simp
    _ = _ := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≤ n - i := by simpa using Finset.mem_range.mp hj
      simp only [g, monomialControl_eq_choose, Nat.le_add_right, if_true, weight,
        show i + j - i = j by omega, show n - (i + j) = n - i - j by omega, pow_add]
      ring

private theorem sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private def axisRow (axis : Axis) (n : ℕ) (a : Term) : List Term :=
  (List.range (n + 1)).map fun j ↦
    ⟨axis.set a.index j, a.coeff * (monomialControl n (axis.get a.index) j : ℚ)⟩

/-- Change one coordinate of the power expansion to Bernstein coordinates. -/
def transform (axis : Axis) (n : ℕ) : List Term → List Term
  | [] => []
  | a :: p => merge (axisRow axis n a) (transform axis n p)

private theorem weighted_axisRow (axis : Axis) {n : ℕ} (x : ℝ)
    (other : Index → ℝ) (hinv : ∀ i j, other (axis.set i j) = other i)
    (a : Term) (ha : axis.get a.index ≤ n) :
    weighted (fun i ↦ weight n (axis.get i) x * other i) (axisRow axis n a) =
      (a.coeff : ℝ) * (x ^ axis.get a.index * other a.index) := by
  simp only [weighted, axisRow, List.map_map, Function.comp_apply, Axis.get_set,
    hinv, Rat.cast_mul, Rat.cast_natCast, sum_map_range]
  rw [monomial_eq_control_sum ha x, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem transform_sound (axis : Axis) {n : ℕ} (x : ℝ)
    (other : Index → ℝ) (hinv : ∀ i j, other (axis.set i j) = other i)
    (p : List Term) (hp : ∀ a ∈ p, axis.get a.index ≤ n) :
    weighted (fun i ↦ weight n (axis.get i) x * other i) (transform axis n p) =
      weighted (fun i ↦ x ^ axis.get i * other i) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have htail : ∀ b ∈ p, axis.get b.index ≤ n := fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)
    rw [transform, weighted_merge, weighted_axisRow axis x other hinv a (hp a List.mem_cons_self),
      ih htail, weighted_cons]

private theorem transform_indices (axis : Axis) {n : ℕ} {p : List Term} {P : Index → Prop}
    (h : ∀ a ∈ p, ∀ j ≤ n, P (axis.set a.index j)) :
    ∀ a ∈ transform axis n p, P a.index := by
  induction p with
  | nil => simp [transform]
  | cons a p ih =>
    rw [transform]
    apply index_mem_merge
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact h a List.mem_cons_self j (by simpa using List.mem_range.mp hj)
    · exact ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-- Rational control net on a rectangular cube. -/
def controls (p : PowerBasis) (n m l : ℕ) : List Term :=
  transform .third l (transform .second m (transform .first n p.trim.terms))

/-- Check the coordinate degrees of the nonzero power coefficients. -/
def degreesFit (p : PowerBasis) (n m l : ℕ) : Bool :=
  p.trim.terms.all fun a ↦ decide (a.index.1 ≤ n ∧ a.index.2.1 ≤ m ∧ a.index.2.2 ≤ l)

/-- Weight of one tensor basis vector on the cube. -/
def cubeWeight (n m l : ℕ) (x y z : ℝ) (i : Index) : ℝ :=
  weight n i.1 x * weight m i.2.1 y * weight l i.2.2 z

/-- The exact trivariate change of basis evaluates the original polynomial. -/
theorem controls_eval (p : PowerBasis) {n m l : ℕ} (h : degreesFit p n m l = true)
    (x y z : ℝ) : weighted (cubeWeight n m l x y z) (controls p n m l) = p.eval x y z := by
  let p₀ := p.trim.terms
  let p₁ := transform .first n p₀
  let p₂ := transform .second m p₁
  have hp₀ (a : Term) (ha : a ∈ p₀) :
      a.index.1 ≤ n ∧ a.index.2.1 ≤ m ∧ a.index.2.2 ≤ l :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp h) a ha)
  have hp₁ (a : Term) (ha : a ∈ p₁) : a.index.2.1 ≤ m ∧ a.index.2.2 ≤ l :=
    transform_indices .first (P := fun i ↦ i.2.1 ≤ m ∧ i.2.2 ≤ l)
      (fun b hb _ _ ↦ (hp₀ b hb).2) a ha
  have hp₂ (a : Term) (ha : a ∈ p₂) : a.index.2.2 ≤ l :=
    transform_indices .second (P := fun i ↦ i.2.2 ≤ l)
      (fun b hb _ _ ↦ (hp₁ b hb).2) a ha
  have e₃ := transform_sound .third z (fun i ↦ weight n i.1 x * weight m i.2.1 y)
    (by intros; rfl) p₂ hp₂
  have e₂ := transform_sound .second y (fun i ↦ weight n i.1 x * z ^ i.2.2)
    (by intros; rfl) p₁ (fun a ha ↦ (hp₁ a ha).1)
  have e₁ := transform_sound .first x (fun i ↦ y ^ i.2.1 * z ^ i.2.2)
    (by intros; rfl) p₀ (fun a ha ↦ (hp₀ a ha).1)
  calc
    _ = weighted (fun i ↦ weight l i.2.2 z * (weight n i.1 x * weight m i.2.1 y))
        (transform .third l p₂) := by
      unfold controls
      congr 1
      funext i
      unfold cubeWeight
      ring
    _ = weighted (fun i ↦ z ^ i.2.2 * (weight n i.1 x * weight m i.2.1 y)) p₂ := e₃
    _ = weighted (fun i ↦ weight m i.2.1 y * (weight n i.1 x * z ^ i.2.2)) p₂ := by
      congr 1
      funext i
      ring
    _ = weighted (fun i ↦ y ^ i.2.1 * (weight n i.1 x * z ^ i.2.2)) p₁ := e₂
    _ = weighted (fun i ↦ weight n i.1 x * (y ^ i.2.1 * z ^ i.2.2)) p₁ := by
      congr 1
      funext i
      ring
    _ = weighted (fun i ↦ x ^ i.1 * (y ^ i.2.1 * z ^ i.2.2)) p₀ := e₁
    _ = p.trim.eval x y z := by
      unfold PowerBasis.eval
      congr 1
      funext i
      simp [PowerBasis.power, mul_assoc]
    _ = _ := PowerBasis.eval_trim p x y z

/-- Check nonnegativity of the net and positivity at eight corner indices. -/
def positiveCube (p : List Term) (n m l : ℕ) : Bool :=
  (p.all fun a ↦ decide (0 ≤ a.coeff)) &&
    [0, n].all fun i ↦ [0, m].all fun j ↦ [0, l].all fun k ↦
      p.any fun a ↦ decide (a.index = (i, j, k) ∧ 0 < a.coeff)

private theorem weighted_pos {w : Index → ℝ} {p : List Term}
    (hn : ∀ a ∈ p, 0 ≤ (a.coeff : ℝ) * w a.index)
    (ht : ∃ a ∈ p, 0 < (a.coeff : ℝ) * w a.index) : 0 < weighted w p := by
  induction p with
  | nil => simp at ht
  | cons a p ih =>
    have htail (b : Term) (hb : b ∈ p) : 0 ≤ (b.coeff : ℝ) * w b.index :=
      hn b (List.mem_cons_of_mem a hb)
    rw [weighted_cons]
    obtain ⟨b, hb, hbpos⟩ := ht
    rcases List.mem_cons.mp hb with rfl | hb
    · apply add_pos_of_pos_of_nonneg hbpos
      unfold weighted
      apply List.sum_nonneg
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact htail d hd
    · exact add_pos_of_nonneg_of_pos (hn a List.mem_cons_self) (ih htail ⟨b, hb, hbpos⟩)

private theorem corner_weight_pos (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    0 < weight n (if x = 1 then n else 0) x := by
  by_cases h : x = 1
  · simp [h, weight]
  · simp only [if_neg h, weight, pow_zero, Nat.sub_zero, one_mul]
    exact pow_pos (sub_pos.mpr (hx.lt_of_ne h)) n

/-- A verified net gives strict positivity on the entire closed cube. -/
theorem controls_pos (p : PowerBasis) {n m l : ℕ}
    (hd : degreesFit p n m l = true) (hc : positiveCube (controls p n m l) n m l = true)
    {x y z : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 < p.eval x y z := by
  rw [← controls_eval p hd x y z]
  obtain ⟨hn, hcorner⟩ := Bool.and_eq_true_iff.mp hc
  apply weighted_pos
  · intro a ha
    have ha₀ : 0 ≤ a.coeff := decide_eq_true_eq.mp (List.all_eq_true.mp hn a ha)
    have hw : 0 ≤ cubeWeight n m l x y z a.index := by
      unfold cubeWeight weight
      exact mul_nonneg (mul_nonneg
        (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
        (mul_nonneg (pow_nonneg hy.1 _) (pow_nonneg (sub_nonneg.mpr hy.2) _)))
        (mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg (sub_nonneg.mpr hz.2) _))
    exact mul_nonneg (by exact_mod_cast ha₀) hw
  · let i := if x = 1 then n else 0
    let j := if y = 1 then m else 0
    let k := if z = 1 then l else 0
    have hi : i ∈ [0, n] := by dsimp [i]; split <;> simp
    have hj : j ∈ [0, m] := by dsimp [j]; split <;> simp
    have hk : k ∈ [0, l] := by dsimp [k]; split <;> simp
    have hface := List.all_eq_true.mp (List.all_eq_true.mp hcorner i hi) j hj
    have hs := List.all_eq_true.mp hface k hk
    obtain ⟨a, ha, hav⟩ := List.any_eq_true.mp hs
    obtain ⟨haindex, hac⟩ := decide_eq_true_eq.mp hav
    refine ⟨a, ha, mul_pos (by exact_mod_cast hac) ?_⟩
    rw [haindex]
    exact mul_pos (mul_pos (corner_weight_pos n hx.2) (corner_weight_pos m hy.2))
      (corner_weight_pos l hz.2)

end SPR.N7.EndpointCertificate
