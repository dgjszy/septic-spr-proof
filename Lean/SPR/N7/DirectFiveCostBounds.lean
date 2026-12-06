import SPR.N7.DirectFivePoleChart

/-!
# Strict costs at the original direct five contacts

The chord price is the secant of the saturated upper spectrum after
removing its two early linear factors. The head price uses the secant of
the lower spectrum after removing one copy of its two late factors.
Both comparisons use the exact pole weights of the original spectra.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

namespace DirectFiveSpectra

noncomputable section

private theorem poleSum_sub_eq {ι : Type*} [Fintype ι] {p L : ι → ℝ} {x y : ℝ}
    (hx : ∀ i, x ≠ p i) (hy : ∀ i, y ≠ p i) :
    poleSum p L y - poleSum p L x = (x - y) *
      ∑ i, L i / ((x - p i) * (y - p i)) := by
  unfold poleSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [sub_ne_zero.mpr (hx i), sub_ne_zero.mpr (hy i)]
  ring

variable {K : Box 7} {B : ℝ[X]} (E : DirectFiveSpectra K B)

private theorem numerator_secant {P : ℝ[X]} (hm : P.Monic) (hd : P.natDegree = 5)
    {x y : ℝ} (hx : ∀ i, x ≠ E.poleNodes i) (hy : ∀ i, y ≠ E.poleNodes i)
    (hxy : x ≠ y) :
    ∑ i, residue E.polePolynomial P E.poleNodes i /
      ((x - E.poleNodes i) * (y - E.poleNodes i)) =
      -1 - (P.eval y / E.polePolynomial.eval y -
        P.eval x / E.polePolynomial.eval x) / (y - x) := by
  have hdeg : P.natDegree ≤ Fintype.card (Fin 4) + 1 := by rw [hd]; decide
  have he := secant_eval_div_eq_slope_sub_residues E.poleNodes_injective E.polePolynomial_ne_zero
    E.polePolynomial_factors hdeg (E.polePolynomial_eval_ne_zero hx)
    (E.polePolynomial_eval_ne_zero hy) hxy hx hy
  have htop : P.coeff (Fintype.card (Fin 4) + 1) = 1 := by
    change P.coeff 5 = 1
    rw [← hd, hm.coeff_natDegree]
  rw [htop, E.polePolynomial_lc, div_neg, div_one] at he
  linarith only [he]

private theorem upper_low_difference {t : ℝ} (ht : 0 ≤ t) :
    E.upperSpectrum.eval t =
      ((t - E.nodes 2) * (t - E.nodes 3)) ^ 2 * E.residual.eval t +
        E.polePolynomial.eval t * (oddWidth K).eval t := by
  have h := E.spectrum_difference t ht
  rw [E.lower_factor, eval_mul, eval_pow, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
    E.reference_odd] at h
  rw [E.polePolynomial_eval]
  linear_combination h

/-- The two original C06 costs are strictly positive in a monic direct
chart. The head inequality uses the actual first source even root. -/
theorem strict_costs :
    let u := E.nodes 0
    let v := E.nodes 1
    let a := E.nodes 2
    let b := E.nodes 3
    let f := E.upperEvenRoots 0
    let V := oddWidth K
    0 < 1 + (V.eval b / ((b - u) * (b - v)) -
      V.eval a / ((a - u) * (a - v))) / (b - a) ∧
    V.eval v / ((v - a) * (v - b)) +
      ((f - a) * (f - b)) * E.residual.eval f / E.polePolynomial.eval f < v - f := by
  dsimp only
  let u := E.nodes 0
  let v := E.nodes 1
  let a := E.nodes 2
  let b := E.nodes 3
  let f := E.upperEvenRoots 0
  let p := E.poleNodes
  let T := E.polePolynomial
  let Q := E.upperSpectrum
  let V := oddWidth K
  let L i := residue T Q p i / ((a - p i) * (v - p i))
  let G := (X - C u) * (X - C v)
  let A := (X - C a) * (X - C b)
  let W := X - C (E.nodes 4)
  let N := (X + C E.β) * G * W ^ 2
  let M := A * E.residual
  have hg (t : ℝ) : G.eval t = (t - u) * (t - v) := by simp [G]
  have hm (t : ℝ) : M.eval t = ((t - a) * (t - b)) * E.residual.eval t := by simp [M, A]
  have hgM : G.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have haM : A.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hwM : W.Monic := monic_X_sub_C _
  have hnM : N.Monic := ((monic_X_add_C _).mul hgM).mul (hwM.pow 2)
  have hmM : M.Monic := haM.mul E.residual_monic
  have hgd : G.natDegree = 2 := by simp [G, (monic_X_sub_C u).natDegree_mul (monic_X_sub_C v)]
  have had : A.natDegree = 2 := by simp [A, (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
  have hnd : N.natDegree = 5 := by
    rw [show N = ((X + C E.β) * G) * W ^ 2 by rfl,
      ((monic_X_add_C E.β).mul hgM).natDegree_mul (hwM.pow 2),
      (monic_X_add_C E.β).natDegree_mul hgM, hgd, natDegree_pow]
    simp [W]
  have hmd : M.natDegree = 5 := by
    rw [show M = A * E.residual by rfl, haM.natDegree_mul E.residual_monic, had, E.residual_degree]
  have hq (t : ℝ) : Q.eval t = G.eval t * N.eval t := by
    rw [E.upper_factor, hg]
    simp [N, W, hg]
    ring
  have huvp : u < v := E.nodes_order (by decide)
  have hab : a < b := E.nodes_order (by decide)
  have hva : v < a := E.late_first_gap.trans E.early_second_gap
  have hfuv : f < u := E.first_even_before_first_pole.trans E.first_pole_before
  have ha₀ : 0 < a := E.first_even_pos.trans (hfuv.trans (huvp.trans hva))
  have hv₀ : 0 < v := E.first_even_pos.trans (hfuv.trans huvp)
  have hu := fun i ↦ (E.node_ne_pole i).1
  have hv := fun i ↦ (E.node_ne_pole i).2.1
  have ha := fun i ↦ (E.node_ne_pole i).2.2.1
  have hb := fun i ↦ (E.node_ne_pole i).2.2.2
  have hf := E.head_ne_pole
  have hu' (i : Fin 4) : u - p i ≠ 0 := sub_ne_zero.mpr (hu i)
  have hv' (i : Fin 4) : v - p i ≠ 0 := sub_ne_zero.mpr (hv i)
  have ha' (i : Fin 4) : a - p i ≠ 0 := sub_ne_zero.mpr (ha i)
  have hb' (i : Fin 4) : b - p i ≠ 0 := sub_ne_zero.mpr (hb i)
  have hf' (i : Fin 4) : f - p i ≠ 0 := sub_ne_zero.mpr (hf i)
  have coeff_pole (i : Fin 4) : T.derivative.eval (p i) ≠ 0 := by
    rw [derivative_at_node E.polePolynomial_factors]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr E.polePolynomial_ne_zero)
      (nodeOmit_eval_ne_zero E.poleNodes_injective i)
  have hAprice (i : Fin 4) :
      L i / ((u - p i) * (b - p i)) =
        residue T N p i / ((a - p i) * (b - p i)) := by
    dsimp only [L, residue]
    rw [hq, hg]
    field_simp [coeff_pole i, hu' i, hv' i, ha' i, hb' i]
    ring
  have hbprice (i : Fin 4) :
      L i / ((f - p i) * (b - p i)) =
        residue T M p i / ((f - p i) * (v - p i)) := by
    dsimp only [L, residue]
    have h := E.upper_low_difference (E.poleNodes_nonneg i)
    change Q.eval (p i) = ((p i - a) * (p i - b)) ^ 2 * E.residual.eval (p i) +
      T.eval (p i) * V.eval (p i) at h
    rw [h, hm]
    have hTp : T.eval (p i) = 0 := by
      change E.polePolynomial.eval (p i) = 0
      rw [E.polePolynomial_factors, ← nodeOmit_factor p i]
      simp
    rw [hTp, zero_mul, add_zero]
    field_simp [coeff_pole i, hf' i, hv' i, ha' i, hb' i]
    ring
  have hNa : N.eval a / T.eval a = V.eval a / ((a - u) * (a - v)) := by
    have h := E.upper_low_difference ha₀.le
    rw [hq, hg, sub_self, zero_mul, zero_pow two_ne_zero, zero_mul, zero_add] at h
    apply (div_eq_div_iff (E.polePolynomial_eval_ne_zero ha)
      (mul_ne_zero (sub_ne_zero.mpr (huvp.trans hva).ne') (sub_ne_zero.mpr hva.ne'))).mpr
    linear_combination h
  have hNb : N.eval b / T.eval b = V.eval b / ((b - u) * (b - v)) := by
    have h := E.upper_low_difference (ha₀.trans hab).le
    rw [hq, hg, sub_self, mul_zero, zero_pow two_ne_zero, zero_mul, zero_add] at h
    apply (div_eq_div_iff (E.polePolynomial_eval_ne_zero hb)
      (mul_ne_zero (sub_ne_zero.mpr (huvp.trans (hva.trans hab)).ne')
        (sub_ne_zero.mpr (hva.trans hab).ne'))).mpr
    linear_combination h
  have hMv : M.eval v / T.eval v = -(V.eval v / ((v - a) * (v - b))) := by
    have h : Q.eval v = ((v - a) * (v - b)) ^ 2 * E.residual.eval v +
        T.eval v * V.eval v := E.upper_low_difference hv₀.le
    rw [hq, hg, sub_self, mul_zero, zero_mul] at h
    have hden : (v - a) * (v - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hva.ne) (sub_ne_zero.mpr (hva.trans hab).ne)
    rw [← neg_div, div_eq_div_iff (E.polePolynomial_eval_ne_zero hv) hden, hm]
    linear_combination -h
  have horder := E.polePrice_order
  change poleSum p L u < poleSum p L f ∧ poleSum p L f < poleSum p L b at horder
  have hcost₁ : 0 < (b - u) *
      (1 + (V.eval b / ((b - u) * (b - v)) - V.eval a / ((a - u) * (a - v))) / (b - a)) := by
    have he := poleSum_sub_eq (L := L) hu hb
    change poleSum p L b - poleSum p L u =
      (u - b) * ∑ i, L i / ((u - p i) * (b - p i)) at he
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hAprice i
    have hsec := E.numerator_secant hnM hnd ha hb hab.ne
    change ∑ i, residue T N p i / ((a - p i) * (b - p i)) =
      -1 - (N.eval b / T.eval b - N.eval a / T.eval a) / (b - a) at hsec
    rw [hsum, hsec, hNa, hNb] at he
    exact (sub_pos.mpr (horder.1.trans horder.2)).trans_eq (he.trans (by ring))
  have hcost₂ : 0 < ((b - f) / (v - f)) *
      ((v - f) - (V.eval v / ((v - a) * (v - b)) +
        ((f - a) * (f - b)) * E.residual.eval f / T.eval f)) := by
    have he := poleSum_sub_eq (L := L) hf hb
    change poleSum p L b - poleSum p L f =
      (f - b) * ∑ i, L i / ((f - p i) * (b - p i)) at he
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hbprice i
    have hsec := E.numerator_secant hmM hmd hf hv (hfuv.trans huvp).ne
    change ∑ i, residue T M p i / ((f - p i) * (v - p i)) =
      -1 - (M.eval v / T.eval v - M.eval f / T.eval f) / (v - f) at hsec
    rw [hsum, hsec, hMv, hm] at he
    have hident : (f - b) * (-1 - (-(V.eval v / ((v - a) * (v - b))) -
        ((f - a) * (f - b)) * E.residual.eval f / T.eval f) / (v - f)) =
        (b - f) / (v - f) *
          ((v - f) - (V.eval v / ((v - a) * (v - b)) +
            ((f - a) * (f - b)) * E.residual.eval f / T.eval f)) := by
      field_simp [sub_ne_zero.mpr (hfuv.trans huvp).ne',
        sub_ne_zero.mpr hva.ne, sub_ne_zero.mpr (hva.trans hab).ne,
        E.polePolynomial_eval_ne_zero hf]
      ring
    rw [hident] at he
    rw [← he]
    exact sub_pos.mpr horder.2
  exact ⟨pos_of_mul_pos_right hcost₁ (sub_nonneg.mpr (huvp.trans (hva.trans hab)).le),
    sub_pos.mp (pos_of_mul_pos_right hcost₂
      (div_nonneg (sub_nonneg.mpr (hfuv.trans (huvp.trans (hva.trans hab))).le)
        (sub_nonneg.mpr (hfuv.trans huvp).le)))⟩

end
end DirectFiveSpectra
end SPR.N7
