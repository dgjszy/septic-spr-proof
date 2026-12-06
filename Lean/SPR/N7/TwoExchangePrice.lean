import SPR.N7.PoleInterpolation

/-!
# The price comparison after the two auxiliary exchanges

The quotient of the saturated spectrum by the reference factors and the three
modified source factors has constant polynomial part. At the later contact its
source residues give the exact price comparison.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

noncomputable section

/-- The cubic with leading coefficient minus one and the three source roots given. -/
def sourceTriple (x y z : ℝ) : ℝ[X] := (C x - X) * (C y - X) * (C z - X)

theorem sourceTriple_eval (x y z t : ℝ) :
    (sourceTriple x y z).eval t = (x - t) * (y - t) * (z - t) := by
  simp [sourceTriple]

/-- The normalized source cubic has leading coefficient minus one. -/
theorem sourceTriple_lc (x y z : ℝ) : (sourceTriple x y z).leadingCoeff = -1 := by
  have h (t : ℝ) : C t - X = -(X - C t) := by ring
  unfold sourceTriple
  rw [h x, h y, h z]
  simp only [leadingCoeff_mul, leadingCoeff_neg, leadingCoeff_X_sub_C]
  norm_num

/-- The normalized source cubic is minus the monic node product. -/
theorem sourceTriple_factors (x y z : ℝ) :
    sourceTriple x y z = C (sourceTriple x y z).leadingCoeff *
      nodeProduct (![x, y, z] : Fin 3 → ℝ) := by
  rw [sourceTriple_lc, nodeProduct, Fin.prod_univ_three]
  change sourceTriple x y z = C (-1) * ((X - C x) * (X - C y) * (X - C z))
  simp only [sourceTriple, map_neg, map_one]
  ring

private theorem sourceTriple_derivative_at_roots {x y z : ℝ} :
    (sourceTriple x y z).derivative.eval x = -(y - x) * (z - x) ∧
    (sourceTriple x y z).derivative.eval y = -(x - y) * (z - y) ∧
    (sourceTriple x y z).derivative.eval z = -(x - z) * (y - z) := by
  simp [sourceTriple, derivative_mul, derivative_sub]; ring

private theorem exchange_residue_at_poles {ι : Type*} {p : ι → ℝ} {A Q : ℝ[X]}
    {f₁ f₂ b u z : ℝ} (hf₁ : ∀ i, f₁ ≠ p i) (hf₂ : ∀ i, f₂ ≠ p i)
    (hb : ∀ i, b ≠ p i) (hu : ∀ i, u ≠ p i) (hz : ∀ i, z ≠ p i)
    (hA' : ∀ i, A.derivative.eval (p i) ≠ 0) :
    let n i := Q.eval (p i) / (A.derivative.eval (p i) * (sourceTriple f₁ f₂ z).eval (p i))
    (fun i ↦ Q.eval (p i) / (A.derivative.eval (p i) * (sourceTriple b u z).eval (p i))) =
      exchangePoleWeights p (exchangePoleWeights p n f₁ b) f₂ u := by
  funext i
  simp only [exchangePoleWeights, sourceTriple_eval]
  field_simp [hA' i, sub_ne_zero.mpr (hf₁ i), sub_ne_zero.mpr (hf₂ i), sub_ne_zero.mpr (hb i),
    sub_ne_zero.mpr (hu i), sub_ne_zero.mpr (hz i)]

/-- For the two exchanged roots, the reference pole sum with its constant
part bounds the price paid at the later source root. -/
theorem two_exchange_price_with_constant {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : Function.Injective p) {A Q : ℝ[X]}
    (hA : A = C A.leadingCoeff * nodeProduct p) (hQd : Q.natDegree ≤ Fintype.card ι + 3)
    {b u v z W c : ℝ} (hbu : b < u) (huv : u < v) (hvz : v < z)
    (hb : ∀ i, b ≠ p i) (hu : ∀ i, u ≠ p i) (hz : ∀ i, z ≠ p i)
    (hAb : A.eval b ≠ 0) (hAv : A.eval v ≠ 0)
    (hQb : Q.eval b = A.eval b * W) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hn : 0 < c + poleSum p
      (fun i ↦ Q.eval (p i) / (A.derivative.eval (p i) * (sourceTriple b u z).eval (p i))) v) :
    (Q.coeff (Fintype.card ι + 3) / (A.leadingCoeff * (sourceTriple b u z).leadingCoeff) - c) *
        (z - b) + (Q.eval z / A.eval z) / ((z - u) * (z - v)) <
      W / ((u - b) * (v - b)) := by
  classical
  let q : Fin 3 → ℝ := ![b, u, z]
  let F := sourceTriple b u z
  have hv₀ := (hbu.trans huv).ne
  have hbz := hbu.trans (huv.trans hvz)
  have huz := huv.trans hvz
  have hq : Function.Injective q := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [q, hbu.ne, hbz.ne, huz.ne,
      hbu.ne.symm, hbz.ne.symm, huz.ne.symm] at e ⊢
  have hd (i : ι) (j : Fin 3) : p i ≠ q j := by
    fin_cases j
    · exact (hb i).symm
    · exact (hu i).symm
    · exact (hz i).symm
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact hAv (eval_zero : (0 : ℝ[X]).eval v = 0)
  have hF0 : F ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    change (sourceTriple b u z).leadingCoeff ≠ 0
    rw [sourceTriple_lc]
    norm_num
  have hFv : F.eval v ≠ 0 := by
    change (sourceTriple b u z).eval v ≠ 0
    rw [sourceTriple_eval]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv₀) (sub_ne_zero.mpr huv.ne))
      (sub_ne_zero.mpr hvz.ne.symm)
  have hF : F = C F.leadingCoeff * nodeProduct q := sourceTriple_factors b u z
  have he := eval_div_mul_eq_topCoeff_add_poleSums hp hq hd hA0 hF0 hA hF
    (by simpa only [Fintype.card_fin] using hQd) hAv hFv
  rw [hQv, zero_div, Fintype.card_fin] at he
  have hz₀ : A.eval z ≠ 0 := by
    conv_lhs => rw [hA]
    rw [eval_mul, eval_C, eval_nodeProduct]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA0)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hz i))
  have hsource : poleSum q (fun j ↦ Q.eval (q j) /
      (A.eval (q j) * F.derivative.eval (q j))) v =
    (-(W / ((u - b) * (v - b))) + (Q.eval z / A.eval z) / ((z - u) * (z - v))) /
      (z - b) := by
    obtain ⟨hFb, hFu, hFz⟩ := sourceTriple_derivative_at_roots (x := b) (y := u) (z := z)
    simp only [poleSum, Fin.sum_univ_three]
    change Q.eval b / (A.eval b * F.derivative.eval b) / (v - b) +
      Q.eval u / (A.eval u * F.derivative.eval u) / (v - u) +
      Q.eval z / (A.eval z * F.derivative.eval z) / (v - z) = _
    dsimp only [F]
    rw [hFb, hFz, hQb, hQu, zero_div, zero_div, add_zero]
    field_simp [hAb, hz₀, sub_ne_zero.mpr hbu.ne.symm, sub_ne_zero.mpr hv₀.symm,
      sub_ne_zero.mpr hbz.ne.symm, sub_ne_zero.mpr huz.ne.symm, sub_ne_zero.mpr hvz.ne.symm,
      sub_ne_zero.mpr hbz.ne, sub_ne_zero.mpr huz.ne, sub_ne_zero.mpr hvz.ne]
    ring
  rw [hsource] at he
  change 0 < c + poleSum p
    (fun i ↦ Q.eval (p i) / (A.derivative.eval (p i) * F.eval (p i))) v at hn
  have hneg : (-(W / ((u - b) * (v - b))) + (Q.eval z / A.eval z) / ((z - u) * (z - v))) /
      (z - b) < c - Q.coeff (Fintype.card ι + 3) / (A.leadingCoeff * F.leadingCoeff) := by
    linarith only [he, hn]
  have hmul := (div_lt_iff₀ (sub_pos.mpr hbz)).mp hneg
  linarith only [hmul]

/-- The price comparison when there are four reference poles and the two
constant parts are zero and one, respectively. -/
theorem two_exchange_price {p : Fin 4 → ℝ} (hp : Function.Injective p)
    {A Q : ℝ[X]} (hA_lc : A.leadingCoeff = -1)
    (hA : A = C A.leadingCoeff * nodeProduct p) (hQ : Q.Monic) (hQd : Q.natDegree = 7)
    {b u v z W : ℝ} (hbu : b < u) (huv : u < v) (hvz : v < z)
    (hb : ∀ i, b ≠ p i) (hu : ∀ i, u ≠ p i) (hz : ∀ i, z ≠ p i)
    (hAb : A.eval b ≠ 0) (hAv : A.eval v ≠ 0)
    (hQb : Q.eval b = A.eval b * W) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hn : 0 < poleSum p
      (fun i ↦ Q.eval (p i) / (A.derivative.eval (p i) * (sourceTriple b u z).eval (p i))) v) :
    z + (Q.eval z / A.eval z) / ((z - u) * (z - v)) < b + W / ((u - b) * (v - b)) := by
  have h := two_exchange_price_with_constant (c := 0) hp hA
    (by simpa only [Fintype.card_fin] using hQd.le) hbu huv hvz hb hu hz hAb hAv hQb hQu hQv
    (by simpa only [zero_add] using hn)
  norm_num only [Fintype.card_fin, hA_lc, sourceTriple_lc, neg_mul_neg, one_mul,
    div_one, sub_zero] at h
  rw [show Q.coeff 7 = 1 by rw [← hQd, coeff_natDegree, hQ.leadingCoeff], one_mul] at h
  linarith only [h]

/-- The two reference zeros ensure positive exchanged pole sum, including
the constant part of the reference ratio. -/
theorem twoExchange_price_of_reference_zeros_with_constant {ι : Type*}
    [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : Function.Injective p)
    {A B Q : ℝ[X]} (hA0 : A ≠ 0) (hA : A = C A.leadingCoeff * nodeProduct p)
    (hBd : B.natDegree ≤ Fintype.card ι) (hQd : Q.natDegree ≤ Fintype.card ι + 3)
    {r₁ r₂ f₁ f₂ b u v z W : ℝ} (hr₁ : r₁ < b) (hf₁ : f₁ < b) (hbr₂ : b < r₂)
    (huf₂ : u < f₂) (hbu : b < u) (huv : u < v) (hvr₂ : v < r₂) (hvz : v < z)
    (hB₁ : B.eval r₁ = 0) (hB₂ : B.eval r₂ = 0)
    (hg₁ : ∀ i, 0 < (r₁ - p i) * (b - p i)) (hg₂ : ∀ i, 0 < (f₁ - p i) * (b - p i))
    (hg₃ : ∀ i, 0 < (v - p i) * (r₂ - p i)) (hg₄ : ∀ i, 0 < (u - p i) * (v - p i))
    (hf₂ : ∀ i, f₂ ≠ p i) (hz : ∀ i, z ≠ p i)
    (hBQ : ∀ i, Q.eval (p i) = B.eval (p i) * (sourceTriple f₁ f₂ z).eval (p i))
    (hn : ∀ i, 0 < residue A B p i)
    (hQb : Q.eval b = A.eval b * W) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) :
    (Q.coeff (Fintype.card ι + 3) / (A.leadingCoeff * (sourceTriple b u z).leadingCoeff) -
        B.coeff (Fintype.card ι) / A.leadingCoeff) * (z - b) +
        (Q.eval z / A.eval z) / ((z - u) * (z - v)) < W / ((u - b) * (v - b)) := by
  classical
  let c := B.coeff (Fintype.card ι) / A.leadingCoeff
  have hAf {x : ℝ} (hx : ∀ i, x ≠ p i) : A.eval x ≠ 0 := by
    conv_lhs => rw [hA]
    rw [eval_mul, eval_C, eval_nodeProduct]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA0)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hx i))
  have gap_left {x y : ℝ} (h : ∀ i, 0 < (x - p i) * (y - p i)) (i : ι) : x ≠ p i :=
    sub_ne_zero.mp (left_ne_zero_of_mul (h i).ne')
  have gap_right {x y : ℝ} (h : ∀ i, 0 < (x - p i) * (y - p i)) (i : ι) : y ≠ p i :=
    sub_ne_zero.mp (right_ne_zero_of_mul (h i).ne')
  have hr₁₀ := hAf (gap_left hg₁)
  have hr₂₀ := hAf (gap_right hg₃)
  have hzero₁ : c + poleSum p (residue A B p) r₁ = 0 := by
    dsimp only [c]
    rw [← eval_div_eq_topCoeff_add_poleSum hp hA0 hA hBd hr₁₀, hB₁, zero_div]
  have hzero₂ : c + poleSum p (residue A B p) r₂ = 0 := by
    dsimp only [c]
    rw [← eval_div_eq_topCoeff_add_poleSum hp hA0 hA hBd hr₂₀, hB₂, zero_div]
  have hpos := poleSum_two_exchanges_with_constant_pos hn hr₁ hf₁ hbr₂ huf₂ huv hvr₂
    hzero₁ hzero₂ hg₁ hg₂ hg₃ hg₄
  have hf₁₀ := gap_left hg₂
  have hb₀ := gap_right hg₁
  have hu₀ := gap_left hg₄
  have hv₀ := gap_right hg₄
  have hdA (i : ι) : A.derivative.eval (p i) ≠ 0 := by
    rw [derivative_at_node hA]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA0) (nodeOmit_eval_ne_zero hp i)
  have hres : (fun i ↦ Q.eval (p i) /
      (A.derivative.eval (p i) * (sourceTriple f₁ f₂ z).eval (p i))) = residue A B p := by
    funext i
    rw [hBQ, residue, mul_div_mul_comm, div_self, mul_one]
    rw [sourceTriple_eval]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hf₁₀ i)) (sub_ne_zero.mpr (hf₂ i)))
      (sub_ne_zero.mpr (hz i))
  apply two_exchange_price_with_constant (c := c) hp hA hQd hbu huv hvz hb₀ hu₀ hz
    (hAf hb₀) (hAf hv₀) hQb hQu hQv
  rwa [exchange_residue_at_poles hf₁₀ hf₂ hb₀ hu₀ hz hdA, hres]

/-- The reference-zero price comparison for an interior chart with four
reference poles, a strictly proper reference ratio and a monic spectrum. -/
theorem twoExchange_price_of_reference_zeros {p : Fin 4 → ℝ} (hp : Function.Injective p)
    {A B Q : ℝ[X]} (hA_lc : A.leadingCoeff = -1)
    (hA : A = C A.leadingCoeff * nodeProduct p) (hBd : B.natDegree < 4)
    (hQ : Q.Monic) (hQd : Q.natDegree = 7)
    {r₁ r₂ f₁ f₂ b u v z W : ℝ} (hr₁ : r₁ < b) (hf₁ : f₁ < b) (hbr₂ : b < r₂)
    (huf₂ : u < f₂) (hbu : b < u) (huv : u < v) (hvr₂ : v < r₂) (hvz : v < z)
    (hB₁ : B.eval r₁ = 0) (hB₂ : B.eval r₂ = 0)
    (hg₁ : ∀ i, 0 < (r₁ - p i) * (b - p i)) (hg₂ : ∀ i, 0 < (f₁ - p i) * (b - p i))
    (hg₃ : ∀ i, 0 < (v - p i) * (r₂ - p i)) (hg₄ : ∀ i, 0 < (u - p i) * (v - p i))
    (hf₂ : ∀ i, f₂ ≠ p i) (hz : ∀ i, z ≠ p i)
    (hBQ : ∀ i, Q.eval (p i) = B.eval (p i) * (sourceTriple f₁ f₂ z).eval (p i))
    (hn : ∀ i, 0 < residue A B p i)
    (hQb : Q.eval b = A.eval b * W) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) :
    z + (Q.eval z / A.eval z) / ((z - u) * (z - v)) < b + W / ((u - b) * (v - b)) := by
  have hA0 : A ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [hA_lc]
    norm_num
  have h := twoExchange_price_of_reference_zeros_with_constant hp hA0 hA
    (by simpa only [Fintype.card_fin] using hBd.le) (by simpa using hQd.le)
    hr₁ hf₁ hbr₂ huf₂ hbu huv hvr₂ hvz hB₁ hB₂ hg₁ hg₂ hg₃ hg₄ hf₂ hz hBQ hn hQb hQu hQv
  norm_num only [Fintype.card_fin, hA_lc, sourceTriple_lc, neg_mul_neg, one_mul, div_one,
    coeff_eq_zero_of_natDegree_lt hBd, zero_div, sub_zero] at h
  rw [show Q.coeff 7 = 1 by rw [← hQd, coeff_natDegree, hQ.leadingCoeff], one_mul] at h
  linarith only [h]

end

end SPR.N7
