import SPR.N7.ComparisonAxes

/-!
# Highest coefficients in the infinity-contact branch

A degree-six weak reference forces the sixth coefficient of every
corner's cleared pairing to be nonnegative. This controls the highest
possible terms of the odd and symmetric comparison polynomials, with
a separate allowance when the latter loses degree.
-/

namespace SPR.N7

open Polynomial Filter SPR.General SPR.General.RadiusBound

noncomputable section

private theorem nonneg_top_coeff {p : ℝ[X]} {n : ℕ} (hn : 0 < n) (hd : p.natDegree ≤ n)
    (h : ∀ x : ℝ, 0 < x → 0 ≤ p.eval x) : 0 ≤ p.coeff n := by
  by_contra! hneg
  have hp₀ : p.coeff n ≠ 0 := hneg.ne
  have hdeg := hd.antisymm (le_natDegree_of_ne_zero hp₀)
  have hpn : p ≠ 0 := by
    intro hz
    simp [hz] at hp₀
  have hd' : 0 < (-p).degree := by
    rw [degree_eq_natDegree (neg_ne_zero.mpr hpn), natDegree_neg, hdeg]
    exact_mod_cast hn
  have hl : 0 ≤ (-p).leadingCoeff := by
    rw [leadingCoeff_neg, leadingCoeff, hdeg]
    exact neg_nonneg.mpr hneg.le
  have ht := (-p).tendsto_atTop_of_leadingCoeff_nonneg hd' hl
  obtain ⟨x, hx, hxp⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually_gt_atTop 0)).exists
  rw [eval_neg] at hxp
  exact hxp.not_ge (neg_nonpos.mpr (h x hx))

private theorem cubic_mul_top {p q : ℝ[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) :
    (p * q).coeff 6 = p.coeff 3 * q.coeff 3 :=
  coeff_mul_add_eq_of_natDegree_le hp hq

private theorem triple_cubic_top {p q r : ℝ[X]}
    (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) (hr : r.natDegree ≤ 3) :
    (p * q * r).coeff 9 = p.coeff 3 * q.coeff 3 * r.coeff 3 := by
  have hab : (p * q).natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add hp hq)
  change (p * q * r).coeff (6 + 3) = _
  rw [coeff_mul_add_eq_of_natDegree_le hab hr, cubic_mul_top hp hq]

private theorem four_cubic_top {p q r s : ℝ[X]}
    (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) (hr : r.natDegree ≤ 3)
    (hs : s.natDegree ≤ 3) :
    (p * q * r * s).coeff 12 = p.coeff 3 * q.coeff 3 * r.coeff 3 * s.coeff 3 := by
  have hab : (p * q).natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add hp hq)
  have habc : (p * q * r).natDegree ≤ 9 := natDegree_mul_le.trans (Nat.add_le_add hab hr)
  change (p * q * r * s).coeff (9 + 3) = _
  rw [coeff_mul_add_eq_of_natDegree_le habc hs, triple_cubic_top hp hq hr]

/-- In the degree-six branch the odd comparison's potential ninth
coefficient is strictly negative. The symmetric comparison's potential
twelfth coefficient is nonnegative, including the exact cancellation case. -/
theorem comparison_tail_of_degree_six {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (hd : (numeratorPoly D.weak).natDegree = 6) :
    let P := comparisonEven (numeratorPoly D.weak)
    let Q := comparisonOdd (numeratorPoly D.weak)
    (∀ e, (oddComparison K P Q e).coeff 9 < 0) ∧
      0 ≤ (symmetricComparison K P Q).coeff 12 := by
  let b := numeratorPoly D.weak
  let P := comparisonEven b
  let Q := comparisonOdd b
  obtain ⟨hb₆, _⟩ := weakReference_coeff_six_one_pos hs hf D
  have ht := weakReference_remaining_types hs hf D
  have h₆ : b.coeff 0 ≠ 0 ∧ IsHurwitz b := by
    rcases ht with ⟨he, _, _⟩ | ⟨_, h, hb⟩ | ⟨he, _, _⟩
    · rw [hd] at he
      contradiction
    · exact ⟨h, hb⟩
    · rw [hd] at he
      contradiction
  have hb₅ : 0 < b.coeff 5 :=
    Hurwitz.hurwitz_coeff_pos h₆.2 (weakReference_properties hs D).2.2.1 5 (hd ▸ by decide)
  have hp : P.natDegree ≤ 3 := by
    unfold P comparisonEven
    rw [if_neg h₆.1]
    exact evenAxis_degree_le hd.le
  have hq : Q.natDegree ≤ 3 := by
    unfold Q comparisonOdd
    rw [if_neg h₆.1]
    have ho : (oddAxis b).natDegree ≤ 2 := oddAxis_degree_le hd.le
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hP₃ : P.coeff 3 = -b.coeff 6 := by
    unfold P comparisonEven
    rw [if_neg h₆.1, coeff_evenAxis]
    norm_num
  have hQ₃ : Q.coeff 3 = b.coeff 5 := by
    unfold Q comparisonOdd
    rw [if_neg h₆.1, show (3 : ℕ) = 2 + 1 from rfl, coeff_X_mul, coeff_oddAxis]
    norm_num
  let H (e : Bool) := (parityCorner K e false).coeff 6
  have hH (e : Bool) : 0 < H e := by
    have he := parityCorner_mem K e false
    exact Hurwitz.hurwitz_coeff_pos (hs _ he) (by rw [he.1.leadingCoeff]; norm_num)
      6 (by rw [he.2.1]; decide)
  have hE (e : Bool) : (evenEnd K e).natDegree ≤ 3 :=
    evenAxis_degree_le (parityCorner_mem K e false).2.1.le
  have hO (o : Bool) : (oddEnd K o).natDegree ≤ 3 :=
    oddAxis_degree_le (parityCorner_mem K false o).2.1.le
  have hF₃ (e : Bool) : (evenEnd K e).coeff 3 = -H e := by
    rw [evenEnd, coeff_evenAxis]
    norm_num [H]
  have hS₃ (o : Bool) : (oddEnd K o).coeff 3 = -1 := by
    have ha := parityCorner_mem K false o
    have h7 : (parityCorner K false o).coeff 7 = 1 := by
      rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    rw [oddEnd, coeff_oddAxis]
    norm_num [h7]
  obtain ⟨_, _, _, hw, _⟩ := weakReference_properties hs D
  have hmargin (e : Bool) : b.coeff 5 ≤ b.coeff 6 * H e := by
    let A := P * evenEnd K e + Q * oddEnd K false
    have hA : A.natDegree ≤ 6 :=
      natDegree_add_le_of_degree_le
        (natDegree_mul_le.trans (Nat.add_le_add hp (hE e)))
        (natDegree_mul_le.trans (Nat.add_le_add hq (hO false)))
    have hnonneg := nonneg_top_coeff (p := A) (show 0 < (6 : ℕ) by decide) hA (by
      intro x hx
      simpa only [A, P, Q, eval_mul, eval_add, evenAxis_parityCorner, oddAxis_parityCorner] using
        comparison_axes_nonneg hs (parityCorner_mem K e false) hw hx)
    simp only [A, coeff_add, cubic_mul_top hp (hE e), cubic_mul_top hq (hO false),
      hP₃, hQ₃, hF₃, hS₃, neg_mul_neg, mul_neg_one] at hnonneg
    exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using hnonneg)
  have hEs : (evenEnd K true + evenEnd K false).natDegree ≤ 3 :=
    natDegree_add_le_of_degree_le (hE true) (hE false)
  have hOs : (oddEnd K true + oddEnd K false).natDegree ≤ 3 :=
    natDegree_add_le_of_degree_le (hO true) (hO false)
  change (∀ e, (oddComparison K P Q e).coeff 9 < 0) ∧
    0 ≤ (symmetricComparison K P Q).coeff 12
  constructor
  · intro e
    simp only [oddComparison, coeff_add, triple_cubic_top hq (hO true) (hO false),
      triple_cubic_top hp (hE e) hOs, hQ₃, hP₃, hF₃, hS₃]
    change 0 < b.coeff 6 at hb₆
    have hprod := mul_pos hb₆ (hH e)
    linarith only [hmargin e, hprod]
  · simp only [symmetricComparison, coeff_add, four_cubic_top hp (hE true) (hE false) hOs,
      four_cubic_top hq (hO true) (hO false) hEs, hP₃, hQ₃, hF₃, hS₃]
    have h₁ := mul_le_mul_of_nonneg_left (hmargin true) (hH false).le
    have h₂ := mul_le_mul_of_nonneg_left (hmargin false) (hH true).le
    linear_combination h₂ + h₁

private theorem degree_mul_cubic {p q : ℝ[X]} {m : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ 3) : (p * q).natDegree ≤ m + 3 :=
  natDegree_mul_le.trans (Nat.add_le_add hp hq)

private theorem degree_mul_cubic_lt {p q : ℝ[X]} {m : ℕ}
    (hp : p.natDegree < m) (hq : q.natDegree ≤ 3) : (p * q).natDegree < m + 3 :=
  natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le hp hq)

private theorem coeff_mul_cubic {p q : ℝ[X]} {m : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ 3) :
    (p * q).coeff (m + 3) = p.coeff m * q.coeff 3 :=
  coeff_mul_add_eq_of_natDegree_le hp hq

private theorem comparison_tail_of_degree_gap {K : Box 7} (hs : K.Stable)
    {P Q : ℝ[X]} {m : ℕ} (hp : P.natDegree < m) (hq : Q.natDegree ≤ m)
    (hQ : Q.coeff m < 0) :
    (∀ o, (evenComparison K P Q o).coeff (m + 6) < 0) ∧
      (∀ e, (oddComparison K P Q e).coeff (m + 6) < 0) ∧
      0 < (symmetricComparison K P Q).coeff (m + 9) := by
  have hE (e : Bool) : (evenEnd K e).natDegree ≤ 3 :=
    evenAxis_degree_le (parityCorner_mem K e false).2.1.le
  have hO (o : Bool) : (oddEnd K o).natDegree ≤ 3 :=
    oddAxis_degree_le (parityCorner_mem K false o).2.1.le
  have hF (e : Bool) : (evenEnd K e).coeff 3 < 0 := by
    have ha := parityCorner_mem K e false
    have hp := Hurwitz.hurwitz_coeff_pos (hs _ ha) (by rw [ha.1.leadingCoeff]; norm_num)
      6 (by rw [ha.2.1]; decide)
    rw [evenEnd, coeff_evenAxis]
    norm_num [hp]
  have hS (o : Bool) : (oddEnd K o).coeff 3 = -1 := by
    have ha := parityCorner_mem K false o
    have h7 : (parityCorner K false o).coeff 7 = 1 := by
      rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    rw [oddEnd, coeff_oddAxis]
    norm_num [h7]
  let F := evenEnd K true + evenEnd K false
  let S := oddEnd K true + oddEnd K false
  have hFdeg : F.natDegree ≤ 3 := natDegree_add_le_of_degree_le (hE true) (hE false)
  have hSdeg : S.natDegree ≤ 3 := natDegree_add_le_of_degree_le (hO true) (hO false)
  have hFneg : F.coeff 3 < 0 := by
    rw [show F.coeff 3 = (evenEnd K true).coeff 3 + (evenEnd K false).coeff 3 from coeff_add ..]
    exact add_neg (hF true) (hF false)
  refine ⟨fun o ↦ ?_, fun e ↦ ?_, ?_⟩
  · have hPlow := degree_mul_cubic_lt (degree_mul_cubic_lt hp (hE true)) (hE false)
    have hQtop₁ := coeff_mul_cubic hq (hO o)
    have hQtop₂ := coeff_mul_cubic (degree_mul_cubic hq (hO o)) hFdeg
    change ((P * evenEnd K true * evenEnd K false + Q * oddEnd K o * F).coeff
      ((m + 3) + 3)) < 0
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt hPlow, zero_add, hQtop₂, hQtop₁, hS o]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hQ (by norm_num)) hFneg
  · have hPlow := degree_mul_cubic_lt (degree_mul_cubic_lt hp (hE e)) hSdeg
    have hQtop₁ := coeff_mul_cubic hq (hO true)
    have hQtop₂ := coeff_mul_cubic (degree_mul_cubic hq (hO true)) (hO false)
    change ((Q * oddEnd K true * oddEnd K false + P * evenEnd K e * S).coeff
      ((m + 3) + 3)) < 0
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt hPlow, add_zero, hQtop₂, hQtop₁,
      hS true, hS false]
    simpa using hQ
  · have hPlow := degree_mul_cubic_lt
      (degree_mul_cubic_lt (degree_mul_cubic_lt hp (hE true)) (hE false)) hSdeg
    have hQdeg₁ := degree_mul_cubic hq (hO true)
    have hQdeg₂ := degree_mul_cubic hQdeg₁ (hO false)
    change 0 < ((P * evenEnd K true * evenEnd K false * S +
      Q * oddEnd K true * oddEnd K false * F).coeff (((m + 3) + 3) + 3))
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt hPlow, zero_add,
      coeff_mul_cubic hQdeg₂ hFdeg, coeff_mul_cubic hQdeg₁ (hO false),
      coeff_mul_cubic hq (hO true), hS true, hS false]
    simpa using mul_pos_of_neg_of_neg hQ hFneg

/-- A degree-seven reference gives strictly negative four P01 top
coefficients and a strictly positive P02 top coefficient. The degree
budget drops by one if the common origin factor is divided out. -/
theorem comparison_tail_of_degree_seven {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (hd : (numeratorPoly D.weak).natDegree = 7) :
    let b := numeratorPoly D.weak
    let P := comparisonEven b
    let Q := comparisonOdd b
    let m := if b.coeff 0 = 0 then 3 else 4
    (∀ o, (evenComparison K P Q o).coeff (m + 6) < 0) ∧
      (∀ e, (oddComparison K P Q e).coeff (m + 6) < 0) ∧
      0 < (symmetricComparison K P Q).coeff (m + 9) := by
  let b := numeratorPoly D.weak
  let P := comparisonEven b
  let Q := comparisonOdd b
  change b.natDegree = 7 at hd
  have h₇ : 0 < b.coeff 7 := by
    rw [← hd, coeff_natDegree]
    exact (weakReference_properties hs D).2.2.1
  have he : (evenAxis b).natDegree ≤ 3 := evenAxis_degree_le hd.le
  have ho : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hd.le
  dsimp only
  by_cases hz : b.coeff 0 = 0
  · rw [if_pos hz]
    have hp : P.natDegree < 3 := by
      unfold P comparisonEven
      rw [if_pos hz, natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hq : Q.natDegree ≤ 3 := by simpa only [Q, comparisonOdd, if_pos hz] using ho
    have hQ : Q.coeff 3 < 0 := by
      unfold Q comparisonOdd
      rw [if_pos hz, coeff_oddAxis]
      norm_num [h₇]
    exact comparison_tail_of_degree_gap hs hp hq hQ
  · rw [if_neg hz]
    have hp : P.natDegree < 4 := by
      unfold P comparisonEven
      rw [if_neg hz]
      omega
    have hq : Q.natDegree ≤ 4 := by
      unfold Q comparisonOdd
      rw [if_neg hz]
      exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    have hQ : Q.coeff 4 < 0 := by
      unfold Q comparisonOdd
      rw [if_neg hz, show (4 : ℕ) = 3 + 1 from rfl, coeff_X_mul, coeff_oddAxis]
      norm_num [h₇]
    exact comparison_tail_of_degree_gap hs hp hq hQ

end

end SPR.N7
