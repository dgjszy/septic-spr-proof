import SPR.N7.EndpointCertificate.IntegerPowerEncoding

/-!
# Structural coefficient bounds for compact integral power expressions

The distributive expansion is used only in correctness lemmas.
The checked computation recurses on the original compact expression
to bound coordinate degrees and the total absolute coefficient.
-/

namespace SPR.N7.EndpointCertificate

open Polynomial

/-- Add the three ordinary exponents of two factors. -/
def exponentAdd (a b : Index) : Index := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- The pairwise products of two lists, before collecting equal terms. -/
def integralPowerProduct (p q : List IntegralPowerTerm) : List IntegralPowerTerm :=
  p.flatMap fun a ↦ q.map fun b ↦ (exponentAdd a.1 b.1, a.2 * b.2)

/-- Degree upper bounds are coordinatewise. -/
def exponentBound (a b : Index) : Bool :=
  decide (a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2)

/-- The componentwise maximum of two degree bounds. -/
def exponentMax (a b : Index) : Index := (max a.1 b.1, max a.2.1 b.2.1, max a.2.2 b.2.2)

/-- A compact integral expression with fixed sparse atoms. -/
inductive IntegralPowerCircuit where
  | atom (terms : List IntegralPowerTerm)
  | add (left right : IntegralPowerCircuit)
  | sub (left right : IntegralPowerCircuit)
  | mul (left right : IntegralPowerCircuit)

namespace IntegralPowerCircuit

instance : Add IntegralPowerCircuit := ⟨.add⟩
instance : Sub IntegralPowerCircuit := ⟨.sub⟩
instance : Mul IntegralPowerCircuit := ⟨.mul⟩

/-- An integer constant is an atom at exponent zero. -/
def constant (z : ℤ) : IntegralPowerCircuit := .atom [((0, 0, 0), z)]

/-- A power keeps the original compact integer expression. -/
def pow (p : IntegralPowerCircuit) : ℕ → IntegralPowerCircuit
  | 0 => constant 1
  | n + 1 => pow p n * p

instance : Pow IntegralPowerCircuit ℕ := ⟨pow⟩

/-- A coordinate of the original cube. -/
def coordinate (a : Axis) : IntegralPowerCircuit :=
  .atom [(a.set (0, 0, 0) 1, 1)]

/-- A fixed integer ordinary table can be used as one atom. -/
def ofPowerBasis (p : PowerBasis) : IntegralPowerCircuit :=
  .atom (p.terms.map fun a ↦ (a.index, a.coeff.num))

/-- Evaluate additions and products on the chosen numerical type. -/
def test {R : Type*} [AddCommMonoid R] [Sub R] [Mul R] [Pow R ℕ]
    (ofInt : ℤ → R) (x y z : R) : IntegralPowerCircuit → R
  | .atom p => (p.map fun a ↦ ofInt a.2 * x ^ a.1.1 * y ^ a.1.2.1 * z ^ a.1.2.2).sum
  | .add p q => test ofInt x y z p + test ofInt x y z q
  | .sub p q => test ofInt x y z p - test ofInt x y z q
  | .mul p q => test ofInt x y z p * test ofInt x y z q

/-- Distribute symbolically for the semantics only. -/
def terms : IntegralPowerCircuit → List IntegralPowerTerm
  | .atom p => p
  | .add p q => terms p ++ terms q
  | .sub p q => terms p ++ (terms q).map fun a ↦ (a.1, -a.2)
  | .mul p q => integralPowerProduct (terms p) (terms q)

/-- An exact upper bound on the sum of absolute coefficients. -/
def budget : IntegralPowerCircuit → ℤ
  | .atom p => integralPowerBudget p
  | .add p q => budget p + budget q
  | .sub p q => budget p + budget q
  | .mul p q => budget p * budget q

/-- Bound each ordinary exponent by inspecting the compact syntax. -/
def degree : IntegralPowerCircuit → Index
  | .atom p => p.foldr (fun a d ↦ exponentMax a.1 d) (0, 0, 0)
  | .add p q => exponentMax (degree p) (degree q)
  | .sub p q => exponentMax (degree p) (degree q)
  | .mul p q => exponentAdd (degree p) (degree q)

end IntegralPowerCircuit

theorem integralPowerBudget_nonneg (p : List IntegralPowerTerm) : 0 ≤ integralPowerBudget p := by
  unfold integralPowerBudget
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg a.2

theorem integralPowerBudget_product (p q : List IntegralPowerTerm) :
    integralPowerBudget (integralPowerProduct p q) =
      integralPowerBudget p * integralPowerBudget q := by
  induction p with
  | nil => simp [integralPowerProduct, integralPowerBudget]
  | cons a p ih =>
    simp only [integralPowerProduct, List.flatMap_cons, integralPowerBudget, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, add_mul]
    simp only [integralPowerBudget, integralPowerProduct] at ih
    rw [ih]
    have h : ((q.map (fun b ↦ (exponentAdd a.1 b.1, a.2 * b.2))).map
        (fun t : IntegralPowerTerm ↦ |t.2|)).sum = |a.2| * (q.map (fun b ↦ |b.2|)).sum := by
      rw [← List.sum_map_mul_left]
      simp only [List.map_map, Function.comp_def, abs_mul]
    rw [h]

theorem IntegralPowerCircuit.budget_exact (p : IntegralPowerCircuit) :
    integralPowerBudget p.terms = p.budget := by
  induction p with
  | atom p => rfl
  | add p q hp hq =>
    simp only [terms, integralPowerBudget, List.map_append, List.sum_append, budget]
    exact congrArg₂ (· + ·) hp hq
  | sub p q hp hq =>
    simp only [terms, integralPowerBudget, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, abs_neg, budget]
    exact congrArg₂ (· + ·) hp hq
  | mul p q hp hq =>
    simp only [terms, integralPowerBudget_product, hp, hq, budget]

theorem IntegralPowerCircuit.degree_bound (p : IntegralPowerCircuit)
    {a : IntegralPowerTerm} (ha : a ∈ p.terms) : exponentBound a.1 p.degree = true := by
  induction p generalizing a with
  | atom p =>
    induction p with
    | nil => simp [terms] at ha
    | cons b p ih =>
      rcases List.mem_cons.mp ha with rfl | hm
      · simp [degree, exponentBound, exponentMax]
      · have hh := decide_eq_true_eq.mp (ih hm)
        simp only [degree, List.foldr_cons, exponentMax, exponentBound, decide_eq_true_eq]
        exact ⟨hh.1.trans (le_max_right _ _), hh.2.1.trans (le_max_right _ _),
          hh.2.2.trans (le_max_right _ _)⟩
  | add p q hp hq =>
    rcases List.mem_append.mp ha with hm | hm
    · have hh := decide_eq_true_eq.mp (hp hm)
      exact decide_eq_true_eq.mpr ⟨hh.1.trans (le_max_left _ _),
        hh.2.1.trans (le_max_left _ _), hh.2.2.trans (le_max_left _ _)⟩
    · have hh := decide_eq_true_eq.mp (hq hm)
      exact decide_eq_true_eq.mpr ⟨hh.1.trans (le_max_right _ _),
        hh.2.1.trans (le_max_right _ _), hh.2.2.trans (le_max_right _ _)⟩
  | sub p q hp hq =>
    rcases List.mem_append.mp ha with hm | hm
    · have hh := decide_eq_true_eq.mp (hp hm)
      exact decide_eq_true_eq.mpr ⟨hh.1.trans (le_max_left _ _),
        hh.2.1.trans (le_max_left _ _), hh.2.2.trans (le_max_left _ _)⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      have hh := decide_eq_true_eq.mp (hq hb)
      exact decide_eq_true_eq.mpr ⟨hh.1.trans (le_max_right _ _),
        hh.2.1.trans (le_max_right _ _), hh.2.2.trans (le_max_right _ _)⟩
  | mul p q hp hq =>
    obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    have h₁ := decide_eq_true_eq.mp (hp hv)
    have h₂ := decide_eq_true_eq.mp (hq hw)
    exact decide_eq_true_eq.mpr ⟨Nat.add_le_add h₁.1 h₂.1, Nat.add_le_add h₁.2.1 h₂.2.1,
      Nat.add_le_add h₁.2.2 h₂.2.2⟩

end SPR.N7.EndpointCertificate
