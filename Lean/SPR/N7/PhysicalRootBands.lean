import SPR.N7.CornerComparisons

/-!
# Cross-axis root bands of actual seventh-order boxes

Independent ordinary coordinates allow the even coefficients of one actual
member and the odd coefficients of another to be combined. Hermite–Biehler
interlacing for that mixed member gives strict separation of the real
parity root bands across the whole box.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- The ordinary monic polynomial using the even coefficients of `a`
and the odd coefficients of `b`. -/
def parityMix (a b : ℝ[X]) : ℝ[X] :=
  monicPoly (n := 7) fun j ↦ if (j : ℕ) % 2 = 0 then a.coeff j else b.coeff j

theorem parityMix_mem {K : Box 7} {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b) :
    K.Contains (parityMix a b) := by
  apply K.contains_monicPoly
  intro j
  split_ifs
  · exact ha.2.2 j
  · exact hb.2.2 j

theorem evenAxis_parityMix {K : Box 7} {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b) :
    evenAxis (parityMix a b) = evenAxis a := by
  ext k
  rw [coeff_evenAxis, coeff_evenAxis]
  congr 1
  by_cases hk : 2 * k < 7
  · let j : Fin 7 := ⟨2 * k, hk⟩
    change (parityMix a b).coeff j = a.coeff j
    rw [parityMix, coeff_monicPoly]
    simp [j]
  · have hm := (parityMix_mem ha hb).2.1
    have hgt : 7 < 2 * k := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hm ▸ hgt),
      coeff_eq_zero_of_natDegree_lt (ha.2.1 ▸ hgt)]

theorem oddAxis_parityMix {K : Box 7} {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b) :
    oddAxis (parityMix a b) = oddAxis b := by
  ext k
  rw [coeff_oddAxis, coeff_oddAxis]
  congr 1
  rcases lt_trichotomy (2 * k + 1) 7 with hk | hk | hk
  · let j : Fin 7 := ⟨2 * k + 1, hk⟩
    change (parityMix a b).coeff j = b.coeff j
    rw [parityMix, coeff_monicPoly]
    simp [j]
  · have hm := parityMix_mem ha hb
    rw [hk, ← hm.2.1, coeff_natDegree, hm.1.leadingCoeff, hm.2.1, ← hb.2.1,
      coeff_natDegree, hb.1.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt ((parityMix_mem ha hb).2.1 ▸ hk),
      coeff_eq_zero_of_natDegree_lt (hb.2.1 ▸ hk)]

private theorem range_roots {p : ℝ[X]} {r : Fin 3 → ℝ} (hp : p ≠ 0)
    (hfac : p = C p.leadingCoeff * ∏ j, (X - C (r j))) :
    Set.range r = {x | p.eval x = 0} := by
  ext x
  have hlead := leadingCoeff_ne_zero.mpr hp
  change x ∈ Set.range r ↔ p.eval x = 0
  have hf := congrArg (eval x) hfac
  simp only [eval_C_mul, eval_prod, eval_sub, eval_X, eval_C] at hf
  rw [hf, mul_eq_zero, or_iff_right hlead, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_range, sub_eq_zero, eq_comm]

/-- The ordered even roots of two actual seventh-order sources agree
when their even axes agree. -/
theorem evenRoots_eq_of_evenAxis_eq {K : Box 7} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) {A : AxisRoots 7 a} {B : AxisRoots 7 b}
    (h : evenAxis a = evenAxis b) : A.even = B.even := by
  have hd : (evenAxis a).natDegree = 3 := by
    rw [evenAxis_degree ha.1 (hs a ha), ha.2.1]
  have hn : evenAxis a ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hd
    omega
  apply (A.even_order.range_inj B.even_order).mp
  rw [range_roots hn A.even_factor, range_roots (h ▸ hn) B.even_factor, h]

/-- The ordered odd roots of two actual seventh-order sources agree
when their odd axes agree. -/
theorem oddRoots_eq_of_oddAxis_eq {K : Box 7} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) {A : AxisRoots 7 a} {B : AxisRoots 7 b}
    (h : oddAxis a = oddAxis b) : A.odd = B.odd := by
  have hd : (oddAxis a).natDegree = 3 := by
    rw [oddAxis_degree ha.1 (hs a ha) (by rw [ha.2.1]; decide), ha.2.1]
  have hn : oddAxis a ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hd
    omega
  apply (A.odd_order.range_inj B.odd_order).mp
  rw [range_roots hn A.odd_factor, range_roots (h ▸ hn) B.odd_factor, h]

/-- Ordered roots at arbitrary actual sources still lie in strict alternating
even and odd bands, because both axes can be realized in one actual member. -/
theorem cross_axis_root_bands {K : Box 7} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b)
    (A : AxisRoots 7 a) (B : AxisRoots 7 b) :
    (∀ (i j : Fin 3), i ≤ j → A.even i < B.odd j) ∧
      (∀ (i j : Fin 3), j < i → B.odd j < A.even i) := by
  have hm := parityMix_mem ha hb
  let C := axisRoots (by decide : 1 ≤ 7) hm.1 hm.2.1 (hs _ hm)
  have hE : C.even = A.even :=
    evenRoots_eq_of_evenAxis_eq hs hm (evenAxis_parityMix ha hb)
  have hO : C.odd = B.odd :=
    oddRoots_eq_of_oddAxis_eq hs hm (oddAxis_parityMix ha hb)
  refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  · rw [← hE, ← hO]
    exact C.even_before_odd i j hij
  · rw [← hE, ← hO]
    exact C.odd_before_even j i hji

/-- The ordinary coefficient midpoint is a member of the closed box. -/
theorem midpoint_mem (K : Box 7) : K.Contains (monicPoly K.midpoint) := by
  apply K.contains_monicPoly
  intro j
  have h := K.ordered j
  unfold Box.midpoint
  exact ⟨by linarith, by linarith⟩

private theorem midpoint_eq_corner_average (K : Box 7) :
    monicPoly K.midpoint = C (1 / 2) * (parityCorner K false false + parityCorner K true true) := by
  ext j
  rw [coeff_C_mul, coeff_add]
  rcases lt_trichotomy j 7 with hj | rfl | hj
  · let i : Fin 7 := ⟨j, hj⟩
    change (monicPoly K.midpoint).coeff i =
      (1 / 2) * ((parityCorner K false false).coeff i + (parityCorner K true true).coeff i)
    rw [coeff_monicPoly, parityCorner_coeff, parityCorner_coeff]
    by_cases h : j / 2 % 2 = 0 <;> simp [i, h, Box.midpoint] <;> ring
  · have top {a : ℝ[X]} (ha : K.Contains a) : a.coeff 7 = 1 := by
      rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    rw [top (midpoint_mem K), top (parityCorner_mem K false false),
      top (parityCorner_mem K true true)]
    norm_num
  · have hz {a : ℝ[X]} (ha : K.Contains a) : a.coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (ha.2.1.trans_lt hj)
    rw [hz (midpoint_mem K), hz (parityCorner_mem K false false),
      hz (parityCorner_mem K true true)]
    ring

/-- The midpoint axes used in the comparisons come from the actual midpoint member. -/
theorem axes_midpoint (K : Box 7) :
    evenAxis (monicPoly K.midpoint) = evenCenter K ∧
      oddAxis (monicPoly K.midpoint) = oddCenter K := by
  have he₀ := evenAxis_parityCorner K false false
  have he₁ := evenAxis_parityCorner K true true
  have ho₀ := oddAxis_parityCorner K false false
  have ho₁ := oddAxis_parityCorner K true true
  constructor
  · ext j
    rw [midpoint_eq_corner_average, evenCenter, ← he₀, ← he₁, coeff_C_mul, coeff_add]
    simp only [coeff_evenAxis, coeff_C_mul, coeff_add]
    ring
  · ext j
    rw [midpoint_eq_corner_average, oddCenter, ← ho₀, ← ho₁, coeff_C_mul, coeff_add]
    simp only [coeff_oddAxis, coeff_C_mul, coeff_add]
    ring

private theorem cubic_root_order {p q : ℝ[X]} {r s : Fin 3 → ℝ}
    (hr : p = C p.leadingCoeff * ∏ i, (X - C (r i)))
    (hs : q = C q.leadingCoeff * ∏ i, (X - C (s i))) (hq : q.leadingCoeff < 0)
    (hsep : ∀ i j : Fin 3, i < j → r i < s j ∧ s i < r j)
    (hpos : ∀ i, p.eval (r i) < q.eval (r i)) :
    r 0 < s 0 ∧ s 1 < r 1 ∧ r 2 < s 2 := by
  have hroot (i : Fin 3) : p.eval (r i) = 0 := by
    have he := congrArg (eval (r i)) hr
    simp only [eval_C_mul, eval_prod, eval_sub, eval_X, eval_C] at he
    rw [he, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  have htest (i : Fin 3) : (r i - s 0) * (r i - s 1) * (r i - s 2) < 0 := by
    have hh := hpos i
    have he := congrArg (eval (r i)) hs
    simp only [Fin.prod_univ_three, eval_C_mul, eval_mul, eval_sub, eval_X, eval_C] at he
    rw [hroot i, he] at hh
    have hn := (mul_pos_iff.mp hh).resolve_left (fun ht ↦ ht.1.not_gt hq)
    simpa only [mul_assoc] using hn.2
  have h₀ : 0 < (r 0 - s 1) * (r 0 - s 2) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (hsep 0 1 (by decide)).1)
      (sub_neg.mpr (hsep 0 2 (by decide)).1)
  have h₁ : (r 1 - s 0) * (r 1 - s 2) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr (hsep 0 1 (by decide)).2)
      (sub_neg.mpr (hsep 1 2 (by decide)).1)
  have h₂ : 0 < (r 2 - s 0) * (r 2 - s 1) :=
    mul_pos (sub_pos.mpr (hsep 0 2 (by decide)).2) (sub_pos.mpr (hsep 1 2 (by decide)).2)
  have ht₀ := htest 0
  rw [mul_assoc] at ht₀
  have ht₁ : ((r 1 - s 0) * (r 1 - s 2)) * (r 1 - s 1) < 0 := by
    convert htest 1 using 1
    ring
  have ht₂ := htest 2
  exact ⟨sub_neg.mp ((mul_neg_iff.mp ht₀).resolve_left (fun h ↦ h.2.not_gt h₀)).1,
    sub_pos.mp ((mul_neg_iff.mp ht₁).resolve_left (fun h ↦ h.1.not_gt h₁)).2,
    sub_neg.mp ((mul_neg_iff.mp ht₂).resolve_right (fun h ↦ h.1.not_gt h₂)).2⟩

/-- Pointwise strict separation of two actual even axes orders their
first, second and third roots in alternating directions. -/
theorem even_roots_order_of_axis_lt {K : Box 7} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b)
    (A : AxisRoots 7 a) (B : AxisRoots 7 b)
    (h : ∀ x : ℝ, 0 < x → (evenAxis a).eval x < (evenAxis b).eval x) :
    A.even 0 < B.even 0 ∧ B.even 1 < A.even 1 ∧ A.even 2 < B.even 2 := by
  have hd : (evenAxis b).natDegree = 3 := by
    rw [evenAxis_degree hb.1 (hs b hb), hb.2.1]
  have h₆ : 0 < b.coeff 6 :=
    Hurwitz.hurwitz_coeff_pos (hs b hb) (by rw [hb.1.leadingCoeff]; norm_num) 6
      (by rw [hb.2.1]; decide)
  have hl : (evenAxis b).leadingCoeff < 0 := by
    rw [leadingCoeff, hd, coeff_evenAxis]
    norm_num [h₆]
  have hBA := (cross_axis_root_bands hs hb ha B A).2
  have hAB := (cross_axis_root_bands hs ha hb A B).2
  apply cubic_root_order A.even_factor B.even_factor hl
  · intro i j hij
    exact ⟨(A.even_before_odd i i le_rfl).trans (hBA j i hij),
      (B.even_before_odd i i le_rfl).trans (hAB j i hij)⟩
  · exact fun i ↦ h _ (A.even_pos i)

/-- Pointwise strict separation of two actual odd axes gives the same
alternating root order. -/
theorem odd_roots_order_of_axis_lt {K : Box 7} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b)
    (A : AxisRoots 7 a) (B : AxisRoots 7 b)
    (h : ∀ x : ℝ, 0 < x → (oddAxis a).eval x < (oddAxis b).eval x) :
    A.odd 0 < B.odd 0 ∧ B.odd 1 < A.odd 1 ∧ A.odd 2 < B.odd 2 := by
  have hd : (oddAxis b).natDegree = 3 := by
    rw [oddAxis_degree hb.1 (hs b hb) (by rw [hb.2.1]; decide), hb.2.1]
  have h₇ : b.coeff 7 = 1 := by rw [← hb.2.1, coeff_natDegree, hb.1.leadingCoeff]
  have hl : (oddAxis b).leadingCoeff < 0 := by
    rw [leadingCoeff, hd, coeff_oddAxis]
    norm_num [h₇]
  have hAB := (cross_axis_root_bands hs ha hb A B).1
  have hBA := (cross_axis_root_bands hs hb ha B A).1
  apply cubic_root_order A.odd_factor B.odd_factor hl
  · intro i j hij
    exact ⟨(A.odd_before_even i j hij).trans (hAB j j le_rfl),
      (B.odd_before_even i j hij).trans (hBA j j le_rfl)⟩
  · exact fun i ↦ h _ (A.odd_pos i)

/-- The interlacing roots of an actual box member. -/
def sourceRoots {K : Box 7} (hs : K.Stable) {a : ℝ[X]} (ha : K.Contains a) : AxisRoots 7 a :=
  axisRoots (by decide) ha.1 ha.2.1 (hs a ha)

/-- The eighteen source events in the order used by the contact-word sieve. -/
def sourceRootEvents (K : Box 7) (hs : K.Stable) : Fin 18 → ℝ :=
  let L := sourceRoots hs (parityCorner_mem K false false)
  let M := sourceRoots hs (midpoint_mem K)
  let H := sourceRoots hs (parityCorner_mem K true true)
  ![L.even 0, M.even 0, H.even 0, L.odd 0, M.odd 0, H.odd 0,
    H.even 1, M.even 1, L.even 1, H.odd 1, M.odd 1, L.odd 1,
    L.even 2, M.even 2, H.even 2, L.odd 2, M.odd 2, H.odd 2]

/-- Both active ordinary widths make the eighteen physical endpoint and
midpoint root events strictly ordered. Other intervals may degenerate. -/
theorem sourceRootEvents_strictMono {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) :
    StrictMono (sourceRootEvents K hs) := by
  let aL := parityCorner K false false
  let aM := monicPoly K.midpoint
  let aH := parityCorner K true true
  have hl : K.Contains aL := parityCorner_mem K false false
  have hm : K.Contains aM := midpoint_mem K
  have hh : K.Contains aH := parityCorner_mem K true true
  let L := sourceRoots hs hl
  let M := sourceRoots hs hm
  let H := sourceRoots hs hh
  obtain ⟨hmE, hmO⟩ := axes_midpoint K
  have hlowE (x : ℝ) (hx : 0 < x) : (evenAxis aL).eval x < (evenAxis aM).eval x := by
    change (evenEnd K false).eval x < (evenAxis (monicPoly K.midpoint)).eval x
    rw [hmE, evenCenter, eval_C_mul, eval_add]
    linarith only [eval_evenEnd_sub_evenEnd K x, (parity_widths_pos hs hf hx).1]
  have hhighE (x : ℝ) (hx : 0 < x) : (evenAxis aM).eval x < (evenAxis aH).eval x := by
    change (evenAxis (monicPoly K.midpoint)).eval x < (evenAxis (parityCorner K true true)).eval x
    rw [hmE, evenAxis_parityCorner, evenCenter, eval_C_mul, eval_add]
    linarith only [eval_evenEnd_sub_evenEnd K x, (parity_widths_pos hs hf hx).1]
  have hlowO (x : ℝ) (hx : 0 < x) : (oddAxis aL).eval x < (oddAxis aM).eval x := by
    change (oddEnd K false).eval x < (oddAxis (monicPoly K.midpoint)).eval x
    rw [hmO, oddCenter, eval_C_mul, eval_add]
    linarith only [eval_oddEnd_sub_oddEnd K x, (parity_widths_pos hs hf hx).2]
  have hhighO (x : ℝ) (hx : 0 < x) : (oddAxis aM).eval x < (oddAxis aH).eval x := by
    change (oddAxis (monicPoly K.midpoint)).eval x < (oddAxis (parityCorner K true true)).eval x
    rw [hmO, oddAxis_parityCorner, oddCenter, eval_C_mul, eval_add]
    linarith only [eval_oddEnd_sub_oddEnd K x, (parity_widths_pos hs hf hx).2]
  obtain ⟨hLE₀, hLE₁, hLE₂⟩ := even_roots_order_of_axis_lt hs hl hm L M hlowE
  obtain ⟨hHE₀, hHE₁, hHE₂⟩ := even_roots_order_of_axis_lt hs hm hh M H hhighE
  obtain ⟨hLO₀, hLO₁, hLO₂⟩ := odd_roots_order_of_axis_lt hs hl hm L M hlowO
  obtain ⟨hHO₀, hHO₁, hHO₂⟩ := odd_roots_order_of_axis_lt hs hm hh M H hhighO
  have hHL := cross_axis_root_bands hs hh hl H L
  have hLH := cross_axis_root_bands hs hl hh L H
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  fin_cases i
  · exact hLE₀
  · exact hHE₀
  · exact hHL.1 0 0 le_rfl
  · exact hLO₀
  · exact hHO₀
  · exact H.odd_before_even 0 1 (by decide)
  · exact hHE₁
  · exact hLE₁
  · exact hLH.1 1 1 le_rfl
  · exact hHO₁
  · exact hLO₁
  · exact L.odd_before_even 1 2 (by decide)
  · exact hLE₂
  · exact hHE₂
  · exact hHL.1 2 2 le_rfl
  · exact hLO₂
  · exact hHO₂

end

end SPR.N7
