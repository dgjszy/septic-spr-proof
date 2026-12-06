import SPR.N6.Algebra.Tail.SyntaxCertificate

/-!
# A coefficient sign test for an entire integer polynomial

Encode distinct monomials in different base-`B` digits. A bit mask checks that
every digit of the integer evaluation is small and unsigned. The bounded-root
lemma then identifies those digits with the actual signed coefficients.
-/
namespace SPR.N6.Tail.DigitSign
open Polynomial Lean.Grind.CommRing
open TermEncoding ExprValue SyntaxBounds

private def repeated (B digit : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digit + B * repeated B digit n

private lemma repeated_formula (B digit n : ℕ) (hB : 1 < B) :
    repeated B digit n = ((B^n-1)/(B-1))*digit := by
  have h (i : ℕ) : (B-1)*repeated B 1 i + 1 = B^i := by
    induction i with
    | zero => simp [repeated]
    | succ i ih =>
      simp only [repeated, pow_succ, ← ih]
      have hb : B-1+1 = B := by omega
      nlinarith only [hb, congrArg (fun x => x * repeated B 1 i) hb]
  have hd : repeated B digit n = repeated B 1 n * digit := by
    induction n with
    | zero => simp [repeated]
    | succ n ih => simp [repeated, ih, Nat.add_mul, Nat.mul_assoc]
  rw [hd, ← h, Nat.add_sub_cancel]
  simp [Nat.mul_div_cancel_left _ (by omega : 0 < B-1)]

private lemma unsigned_polynomial (bits digit n z : ℕ) (hd : digit < 2^bits)
    (hz : z &&& repeated (2^bits) digit n = z) :
    ∃ q : Polynomial ℤ, q.eval ((2^bits : ℕ) : ℤ) = (z : ℤ) ∧
      ∀ i, 0 ≤ q.coeff i ∧ q.coeff i ≤ (digit : ℤ) := by
  induction n generalizing z with
  | zero =>
    simp [repeated] at hz
    subst z
    exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    let B := 2^bits
    let m := repeated B digit n
    have hrem : (digit + B*m) % B = digit := by simp [Nat.add_mod, Nat.mod_eq_of_lt hd, B]
    have hquot : (digit + B*m) / B = m := by
      rw [Nat.add_mul_div_left _ _ (by positivity : 0 < B), Nat.div_eq_of_lt hd, Nat.zero_add]
    have hlo := congrArg (fun a => a % B) hz
    change (z &&& (digit+B*m)) % (2^bits) = z % B at hlo
    rw [Nat.and_mod_two_pow, hrem] at hlo
    have hsmall : z % B ≤ digit := hlo ▸ Nat.and_le_right
    have hhi := congrArg (fun a => a / B) hz
    change (z &&& (digit+B*m)) / (2^bits) = z / B at hhi
    rw [Nat.and_div_two_pow, hquot] at hhi
    obtain ⟨q,hq,hcoeff⟩ := ih (z/B) hhi
    refine ⟨C ((z%B : ℕ) : ℤ) + X*q, ?_, ?_⟩
    · simp only [eval_add, eval_C, eval_mul, eval_X, hq]
      exact_mod_cast Nat.mod_add_div z B
    · intro i
      cases i with
      | zero => simpa using And.intro (Int.natCast_nonneg (z%B)) (Int.ofNat_le.mpr hsmall)
      | succ i => simpa only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add] using hcoeff i

/-- Shift-and-mask criterion in one variable. The base exceeds the sum of the
absolute coefficient bound and the largest permitted unsigned digit. -/
theorem coeff_nonnegative (p : Polynomial ℤ) (bits digit n : ℕ) (hb : 1 < 2^bits)
    (hbound : ∀ i, (p.coeff i).natAbs + digit < 2^bits)
    (hpos : 0 ≤ p.eval ((2^bits : ℕ) : ℤ))
    (hmask : let z := (p.eval ((2^bits : ℕ) : ℤ)).toNat
             z &&& (((2^bits)^n-1)/((2^bits)-1)*digit) = z) :
    ∀ i, 0 ≤ p.coeff i := by
  rw [← repeated_formula _ _ _ hb] at hmask
  have hd : digit < 2^bits := by have := hbound 0; omega
  obtain ⟨q,hq,hc⟩ := unsigned_polynomial bits digit n _ hd hmask
  have heq : p = q := by
    apply sub_eq_zero.mp
    apply NatEncoding.polynomial_eq_zero_of_eval_natCast_eq_zero (lt_trans Nat.zero_lt_one hb)
    · rw [Polynomial.IsRoot, eval_sub, hq, Int.toNat_of_nonneg hpos, sub_self]
    · intro i
      rw [coeff_sub]
      have h := Int.natAbs_sub_le (p.coeff i) (q.coeff i)
      have hi := hc i
      have hcast := Int.natCast_natAbs (q.coeff i)
      rw [abs_of_nonneg hi.1] at hcast
      have hb' := hbound i
      omega
  exact fun i => heq.symm ▸ (hc i).1

-- Mixed radix for (root position, gap difference, middle gap, two width ratios).
private def code (m : E) : ℕ :=
  (((m 0 * 48 + m 1) * 32 + m 2) * 6 + m 3) * 6 + m 4

private def stride : ℕ → ℕ
  | 0 => 55296
  | 1 => 1152
  | 2 => 36
  | 3 => 6
  | 4 => 1
  | _ => 0

/-- Integer evaluation with one separate digit for each possible monomial. -/
def packedVars (bits i : ℕ) : ℤ := ((1 : ℕ) <<< (bits * stride i))

private lemma packed_monomial (bits : ℕ) (m : E) (hs : m.support ⊆ Finset.range 5) :
    m.prod (fun i n => packedVars bits i ^ n) = ((2^bits : ℕ) : ℤ)^code m := by
  rw [Finsupp.prod_of_support_subset m hs _ (by simp)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, packedVars,
    stride, Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
  congr 1
  unfold code
  ring

/-- Bounds for the four lower mixed-radix digits. -/
def fits (e : Expr) : Prop :=
  usesBelow e 5 ∧ syntaxDegree e 1 < 48 ∧ syntaxDegree e 2 < 32 ∧
    syntaxDegree e 3 < 6 ∧ syntaxDegree e 4 < 6

private lemma support_bounds (e : Expr) (h : fits e) {m : E}
    (hm : m ∈ (polyList (expand e)).support) :
    m.support ⊆ Finset.range 5 ∧ m 1 < 48 ∧ m 2 < 32 ∧ m 3 < 6 ∧ m 4 < 6 := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (support_polyList_subset (expand e) hm))
  exact ⟨expand_mem_support_subset_range e 5 h.1 ht,
    (expand_mem_degree e ht 1).trans_lt h.2.1, (expand_mem_degree e ht 2).trans_lt h.2.2.1,
    (expand_mem_degree e ht 3).trans_lt h.2.2.2.1, (expand_mem_degree e ht 4).trans_lt h.2.2.2.2⟩

/-- Tests that the packed integer has only small, unsigned digits in the chosen slots. -/
def unsignedSlots (bits slots : ℕ) (v : ℤ) : Bool :=
  let z := v.toNat
  let mask := ((((1 : ℕ) <<< (bits * slots)) - 1) / (2 ^ bits - 1)) * (2 ^ (bits - 1) - 1)
  decide (0 ≤ v) && (z &&& mask == z)

/-- The upper-ratio chart has 21 leading root-position layers. -/
abbrev unsigned (bits : ℕ) := unsignedSlots bits (21 * 55296)

/-- A successful digit test proves nonnegativity of every supported coefficient,
for any encoding that separates the supported monomials and realizes their powers. -/
theorem supported_coefficients (e : Expr) (bits slots : ℕ) (key : E → ℕ)
    (point : ℕ → ℤ) (hb : 1 < 2 ^ bits)
    (hmass : syntaxMass e + (2 ^ (bits - 1) - 1) < 2 ^ bits)
    (htest : unsignedSlots bits slots (value point e) = true)
    (hmono : ∀ m ∈ (polyList (expand e)).support,
      m.prod (fun i n => point i ^ n) = ((2 ^ bits : ℕ) : ℤ) ^ key m)
    (hinj : Set.InjOn key (↑(polyList (expand e)).support : Set E)) :
    ∀ m ∈ (polyList (expand e)).support, 0 ≤ (polyList (expand e)).coeff m := by
  classical
  let p := polyList (expand e)
  let P := NatEncoding.collapse key p
  have hpoint : P.eval ((2 ^ bits : ℕ) : ℤ) = value point e := by
    rw [← eval₂_polyList_expand, NatEncoding.collapse_eval, MvPolynomial.eval₂_eq]
    exact Finset.sum_congr rfl fun m hm => congrArg (p.coeff m * ·) (hmono m hm).symm
  simp only [unsignedSlots, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htest
  have hc := coeff_nonnegative P bits (2 ^ (bits - 1) - 1) slots hb
    (fun i => by
      have h := (NatEncoding.collapse_coeff_natAbs_le_mass key p i).trans
        (coefficientMass_polyList_le _)
      rw [termMass_expand] at h
      dsimp only [P]
      omega)
    (hpoint ▸ htest.1)
    (by rw [hpoint]; simpa only [Nat.shiftLeft_eq, one_mul, ← Nat.pow_mul] using htest.2)
  intro m hm
  have hi := hc (key m)
  rw [NatEncoding.collapse_coeff, Finset.sum_eq_single_of_mem m hm] at hi
  · simpa using hi
  · exact fun n hn hne => if_neg (fun heq => hne (hinj hn hm heq))

/-- A single closed integer computation certifies the sign for every point of
the real nonnegative orthant. The mass and radix hypotheses prevent carries
and collisions, respectively. -/
theorem orthant (e : Expr) (bits : ℕ) (hb : 1 < 2^bits)
    (hmass : syntaxMass e + (2^(bits-1)-1) < 2^bits) (hfit : fits e)
    (hsign : unsigned bits (value (packedVars bits) e) = true)
    (vars : ℕ → ℝ) (hv : ∀ i, 0 ≤ vars i) : 0 ≤ value vars e := by
  classical
  let p := polyList (expand e)
  rw [← eval₂_polyList_expand, MvPolynomial.eval₂_eq]
  apply Finset.sum_nonneg
  intro m hm
  apply mul_nonneg _ (Finset.prod_nonneg (fun i _ => pow_nonneg (hv i) _))
  change 0 ≤ ((p.coeff m : ℤ) : ℝ)
  suffices 0 ≤ p.coeff m by exact_mod_cast this
  apply supported_coefficients e bits _ code _ hb hmass hsign
    (fun n hn => packed_monomial bits n (support_bounds e hfit hn).1) _ m hm
  intro n hn m hm heq
  obtain ⟨hs,a,b,c,d⟩ := support_bounds e hfit hm
  obtain ⟨hs',a',b',c',d'⟩ := support_bounds e hfit hn
  ext i
  by_cases h : i < 5
  · unfold code at heq
    interval_cases i <;> omega
  · have h₁ : i ∉ m.support := fun hi => h (Finset.mem_range.mp (hs hi))
    have h₂ : i ∉ n.support := fun hi => h (Finset.mem_range.mp (hs' hi))
    rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]

end SPR.N6.Tail.DigitSign
