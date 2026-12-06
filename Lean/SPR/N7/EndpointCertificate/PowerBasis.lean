import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Exact power expansions for the one-end endpoint inequalities

The sparse arithmetic normalizes the trivariate polynomials used in
the endpoint bounds. Its interpretation into real functions is proved
for each operation. The same sparse additions also preserve evaluation
with arbitrary Bernstein weights.
-/

namespace SPR.N7.EndpointCertificate

/-- An exponent in the three cube coordinates. -/
abbrev Index := ℕ × ℕ × ℕ

/-- One term of a finite rational expansion. -/
structure Term where
  index : Index
  coeff : ℚ

/-- Interpret a finite expansion with weights indexed by its exponents. -/
def weighted (weight : Index → ℝ) (p : List Term) : ℝ :=
  (p.map fun a ↦ (a.coeff : ℝ) * weight a.index).sum

@[simp] theorem weighted_nil (weight : Index → ℝ) : weighted weight [] = 0 := rfl

@[simp] theorem weighted_cons (weight : Index → ℝ) (a : Term) (p : List Term) :
    weighted weight (a :: p) = (a.coeff : ℝ) * weight a.index + weighted weight p := rfl

private def precedes (a b : Index) : Bool :=
  (compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2)) == .lt

private def mergeHead (a : Term) (p : List Term) (mergeTail : List Term → List Term) :
    List Term → List Term
  | [] => a :: p
  | b :: q =>
    if a.index = b.index then
      ⟨a.index, a.coeff + b.coeff⟩ :: mergeTail q
    else if precedes a.index b.index then
      a :: mergeTail (b :: q)
    else
      b :: mergeHead a p mergeTail q

/-- Merge by exponent and add the two coefficients at a common index. -/
def merge (p q : List Term) : List Term :=
  List.rec (motive := fun _ ↦ List Term → List Term) id mergeHead p q

private theorem merge_cons_cons (a b : Term) (p q : List Term) :
    merge (a :: p) (b :: q) =
    if a.index = b.index then
      ⟨a.index, a.coeff + b.coeff⟩ :: merge p q
    else if precedes a.index b.index then
      a :: merge p (b :: q)
    else
      b :: merge (a :: p) q := rfl

/-- Merging preserves the sum for any choice of weights. -/
theorem weighted_merge (weight : Index → ℝ) (p q : List Term) :
    weighted weight (merge p q) = weighted weight p + weighted weight q := by
  induction p generalizing q with
  | nil => simp [merge]
  | cons a p ihp =>
    induction q with
    | nil =>
      change weighted weight (a :: p) = weighted weight (a :: p) + 0
      rw [add_zero]
    | cons b q ihq =>
      rw [merge_cons_cons]
      by_cases hab : a.index = b.index
      · rw [if_pos hab]
        simp only [weighted_cons, Rat.cast_add, ihp, hab]
        ring
      · rw [if_neg hab]
        split
        · simp only [weighted_cons, ihp]
          ring
        · simp only [weighted_cons, ihq]
          ring

/-- Merging introduces no new exponent. -/
theorem index_mem_merge {P : Index → Prop} {p q : List Term}
    (hp : ∀ a ∈ p, P a.index) (hq : ∀ a ∈ q, P a.index) :
    ∀ a ∈ merge p q, P a.index := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ihp =>
    have hpt : ∀ b ∈ p, P b.index := fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)
    induction q with
    | nil => exact hp
    | cons b q ihq =>
      have hqt : ∀ c ∈ q, P c.index := fun c hc ↦ hq c (List.mem_cons_of_mem _ hc)
      rw [merge_cons_cons]
      split
      · intro c hc
        rcases List.mem_cons.mp hc with e | hc
        · rw [e]
          exact hp a List.mem_cons_self
        · exact ihp hpt hqt c hc
      · split
        · intro c hc
          rcases List.mem_cons.mp hc with e | hc
          · rw [e]
            exact hp a List.mem_cons_self
          · exact ihp hpt hq c hc
        · intro c hc
          rcases List.mem_cons.mp hc with e | hc
          · rw [e]
            exact hq b List.mem_cons_self
          · exact ihq hqt c hc

/-- A sparse trivariate power expansion with rational coefficients. -/
structure PowerBasis where
  terms : List Term

namespace PowerBasis

/-- The value of one monomial at a real point. -/
def power (x y z : ℝ) (i : Index) : ℝ := x ^ i.1 * y ^ i.2.1 * z ^ i.2.2

/-- Evaluate in the ordinary power basis. -/
def eval (p : PowerBasis) (x y z : ℝ) : ℝ := weighted (power x y z) p.terms

/-- Remove zero coefficients before testing the actual coordinate degrees. -/
def trim (p : PowerBasis) : PowerBasis := ⟨p.terms.filter fun a ↦ decide (a.coeff ≠ 0)⟩

private theorem weighted_filter_nonzero (w : Index → ℝ) (p : List Term) :
    weighted w (p.filter fun a ↦ decide (a.coeff ≠ 0)) = weighted w p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases ha : a.coeff = 0
    · rw [List.filter_cons, decide_eq_false (not_not_intro ha), if_neg Bool.false_ne_true, ih,
        weighted_cons, ha, Rat.cast_zero, zero_mul, zero_add]
    · rw [List.filter_cons, decide_eq_true ha, if_pos rfl, weighted_cons, weighted_cons, ih]

@[simp] theorem eval_trim (p : PowerBasis) (x y z : ℝ) : (p.trim).eval x y z = p.eval x y z :=
  weighted_filter_nonzero _ _

/-- A rational constant polynomial. -/
def constant (c : ℚ) : PowerBasis := ⟨[⟨(0, 0, 0), c⟩]⟩

/-- A single monomial with coefficient one. -/
def monomial (i : Index) : PowerBasis := ⟨[⟨i, 1⟩]⟩

instance (n : ℕ) : OfNat PowerBasis n := ⟨constant n⟩

instance : Add PowerBasis := ⟨fun p q ↦ ⟨merge p.terms q.terms⟩⟩

instance : Neg PowerBasis := ⟨fun p ↦ ⟨p.terms.map fun a ↦ ⟨a.index, -a.coeff⟩⟩⟩

instance : Sub PowerBasis := ⟨fun p q ↦ p + -q⟩

private def shift (a b : Term) : Term :=
  ⟨(a.index.1 + b.index.1, a.index.2.1 + b.index.2.1, a.index.2.2 + b.index.2.2),
     a.coeff * b.coeff⟩

private def convolve : List Term → List Term → List Term
  | [], _ => []
  | a :: p, q => merge (q.map (shift a)) (convolve p q)

instance : Mul PowerBasis := ⟨fun p q ↦ ⟨convolve p.terms q.terms⟩⟩

private def pow (p : PowerBasis) : ℕ → PowerBasis
  | 0 => 1
  | n + 1 => pow p n * p

instance : Pow PowerBasis ℕ := ⟨pow⟩

@[simp] theorem eval_constant (c : ℚ) (x y z : ℝ) :
    (constant c).eval x y z = (c : ℝ) := by
  simp [eval, weighted, constant, power]

@[simp] theorem eval_nat (n : ℕ) (x y z : ℝ) :
    (OfNat.ofNat n : PowerBasis).eval x y z = (n : ℝ) := by
  change (constant (n : ℚ)).eval x y z = _
  simp

@[simp] theorem eval_monomial (i : Index) (x y z : ℝ) :
    (monomial i).eval x y z = power x y z i := by
  simp [eval, weighted, monomial]

@[simp] theorem eval_add (p q : PowerBasis) (x y z : ℝ) :
    (p + q).eval x y z = p.eval x y z + q.eval x y z :=
  weighted_merge _ _ _

private theorem weighted_neg (w : Index → ℝ) (p : List Term) :
    weighted w (p.map fun a ↦ ⟨a.index, -a.coeff⟩) = -weighted w p := by
  induction p with
  | nil => simp [weighted]
  | cons a p ih =>
    change ((-a.coeff : ℚ) : ℝ) * w a.index +
      weighted w (p.map fun b ↦ ⟨b.index, -b.coeff⟩) = -((a.coeff : ℝ) * w a.index + weighted w p)
    rw [Rat.cast_neg, ih]
    ring

@[simp] theorem eval_neg (p : PowerBasis) (x y z : ℝ) :
    (-p).eval x y z = -p.eval x y z :=
  weighted_neg _ _

@[simp] theorem eval_sub (p q : PowerBasis) (x y z : ℝ) :
    (p - q).eval x y z = p.eval x y z - q.eval x y z := by
  change (p + -q).eval x y z = _
  simp [sub_eq_add_neg]

private theorem weighted_shift (x y z : ℝ) (a : Term) (p : List Term) :
    weighted (power x y z) (p.map (shift a)) =
      (a.coeff : ℝ) * power x y z a.index * weighted (power x y z) p := by
  induction p with
  | nil => simp [weighted]
  | cons b p ih =>
    change (((shift a b).coeff : ℚ) : ℝ) * power x y z (shift a b).index +
      weighted (power x y z) (p.map (shift a)) =
      _ * (_ * _ + weighted (power x y z) p)
    rw [ih]
    simp only [shift, power, Rat.cast_mul, pow_add]
    ring

private theorem weighted_convolve (x y z : ℝ) (p q : List Term) :
    weighted (power x y z) (convolve p q) =
      weighted (power x y z) p * weighted (power x y z) q := by
  induction p with
  | nil => simp [convolve, weighted]
  | cons a p ih =>
    rw [convolve, weighted_merge, weighted_shift, ih]
    simp only [weighted_cons]
    ring

@[simp] theorem eval_mul (p q : PowerBasis) (x y z : ℝ) :
    (p * q).eval x y z = p.eval x y z * q.eval x y z :=
  weighted_convolve _ _ _ _ _

@[simp] theorem eval_pow (p : PowerBasis) (n : ℕ) (x y z : ℝ) :
    (p ^ n).eval x y z = (p.eval x y z) ^ n := by
  induction n with
  | zero =>
    change (1 : PowerBasis).eval x y z = _
    simpa only [Nat.cast_one, pow_zero] using eval_nat 1 x y z
  | succ n ih =>
    change (pow p n).eval x y z = _ at ih
    change (pow p n * p).eval x y z = _
    rw [eval_mul, ih, pow_succ]

end PowerBasis

end SPR.N7.EndpointCertificate
