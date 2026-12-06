import SPR.General.RadiusBound.AffineFractions
import SPR.General.RadiusBound.AxisWronskian
import SPR.General.RadiusBound.WidthAxes

/-!
# Nominal parity axes and their positive-residue quotient

The even and odd reflected axes are strictly positive on the nonnegative
ray. The odd/even quotient has a nonnegative constant and strictly
positive masses when written with node-minus-variable denominators.
-/
namespace SPR.General.RadiusBound

open Polynomial
noncomputable section

theorem hurwitz_coeff_nonneg {c : ℝ[X]} (hc : c.Monic) (hs : IsHurwitz c) (j : ℕ) :
    0 ≤ c.coeff j := by
  by_cases hj : j ≤ c.natDegree
  · exact (Hurwitz.hurwitz_coeff_pos hs (by rw [hc.leadingCoeff]; norm_num) j hj).le
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]

theorem evenAxis_coeff_zero_pos {c : ℝ[X]} (hc : c.Monic) (hs : IsHurwitz c) :
    0 < (evenAxis c).coeff 0 := by
  simpa [coeff_evenAxis] using
    Hurwitz.hurwitz_coeff_pos hs (by rw [hc.leadingCoeff]; norm_num) 0 (Nat.zero_le _)

theorem oddAxis_coeff_zero_pos {c : ℝ[X]} (hc : c.Monic) (hs : IsHurwitz c)
    (hn : 1 ≤ c.natDegree) : 0 < (oddAxis c).coeff 0 := by
  simpa [coeff_oddAxis] using
    Hurwitz.hurwitz_coeff_pos hs (by rw [hc.leadingCoeff]; norm_num) 1 hn

private theorem eval_pos_of_nonneg_coeff_zero {A : ℝ[X]} (hc : ∀ j, 0 ≤ A.coeff j)
    (h₀ : 0 < A.coeff 0) {x : ℝ} (hx : 0 ≤ x) : 0 < A.eval x := by
  rw [eval_eq_sum_range, Finset.sum_range_succ']
  simp only [pow_zero,mul_one]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc _) (pow_nonneg hx _)) h₀

private theorem reflect_coeff_cancel (c : ℝ[X]) (j : ℕ) :
    ((evenAxis c).comp (-X)).coeff j = c.coeff (2*j) ∧
      ((oddAxis c).comp (-X)).coeff j = c.coeff (2*j+1) := by
  constructor
  · rw [WideBoxes.coeff_reflect_argument, coeff_evenAxis, ← mul_assoc, ← mul_pow]
    norm_num
  · rw [WideBoxes.coeff_reflect_argument, coeff_oddAxis, ← mul_assoc, ← mul_pow]
    norm_num

theorem reflected_axes_pos {c : ℝ[X]} (hc : c.Monic) (hs : IsHurwitz c) (hn : 1 ≤ c.natDegree)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < (evenAxis c).eval (-x) ∧ 0 < (oddAxis c).eval (-x) := by
  constructor
  · simpa using eval_pos_of_nonneg_coeff_zero (A := (evenAxis c).comp (-X))
      (fun j ↦ (reflect_coeff_cancel c j).1 ▸ hurwitz_coeff_nonneg hc hs (2*j))
      (by simpa [WideBoxes.coeff_reflect_argument] using evenAxis_coeff_zero_pos hc hs) hx
  · simpa using eval_pos_of_nonneg_coeff_zero (A := (oddAxis c).comp (-X))
      (fun j ↦ (reflect_coeff_cancel c j).2 ▸ hurwitz_coeff_nonneg hc hs (2*j+1))
      (by simpa [WideBoxes.coeff_reflect_argument] using oddAxis_coeff_zero_pos hc hs hn) hx

theorem axes_abs_le_reflected {c : ℝ[X]} (hc : c.Monic) (hs : IsHurwitz c)
    {x : ℝ} (hx : 0 ≤ x) :
    |(evenAxis c).eval x| ≤ (evenAxis c).eval (-x) ∧
    |(oddAxis c).eval x| ≤ (oddAxis c).eval (-x) := by
  constructor
  · have h := eval_abs_of_coeff_domination (p := evenAxis c) (q := (evenAxis c).comp (-X))
      hx (fun j ↦ by
        rw [(reflect_coeff_cancel c j).1, coeff_evenAxis, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul,abs_of_nonneg (hurwitz_coeff_nonneg hc hs _)])
    simpa using h
  · have h := eval_abs_of_coeff_domination (p := oddAxis c) (q := (oddAxis c).comp (-X))
      hx (fun j ↦ by
        rw [(reflect_coeff_cancel c j).2, coeff_oddAxis, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul,abs_of_nonneg (hurwitz_coeff_nonneg hc hs _)])
    simpa using h

/-- The nonnegative constant and the positive masses of the odd/even quotient. -/
structure OddOverEven {N : ℕ} (F J : ℝ[X]) (a : Fin N → ℝ) where
  constant : ℝ
  mass : Fin N → ℝ
  constant_nonneg : 0 ≤ constant
  mass_pos : ∀ j, 0 < mass j
  eval_ratio : ∀ x : ℝ, (∀ j, x ≠ a j) →
    J.eval x/F.eval x = constant+∑ j, mass j/(a j-x)
  deriv_ratio : ∀ x : ℝ, (∀ j, x ≠ a j) →
    (J.derivative.eval x*F.eval x-J.eval x*F.derivative.eval x)/(F.eval x)^2 =
      ∑ j, mass j/(x-a j)^2

/-- The center quotient with the complete actual positive even roots. -/
def oddOverEven {n : ℕ} {c : ℝ[X]} (hc : c.Monic) (hd : c.natDegree=n)
    (hn : 1 ≤ n) (hs : IsHurwitz c) (roots : AxisRoots n c) :
    OddOverEven (evenAxis c) (oddAxis c) roots.even := by
  classical
  let F := evenAxis c
  let J := oddAxis c
  let a := roots.even
  have hdF : F.natDegree = n/2 := (evenAxis_degree hc hs).trans (congrArg (·/2) hd)
  have hdJ : J.natDegree ≤ n/2 := (oddAxis_degree_le hd.le).trans (by omega)
  have hFn : F ≠ 0 := by
    intro e
    have h := evenAxis_coeff_zero_pos hc hs
    change 0 < F.coeff 0 at h
    simp [e] at h
  have hfac : F = C F.leadingCoeff*nodeProduct a := roots.even_factor
  let res (j : Fin (n/2)) := residue F J a j
  have hre (j : Fin (n/2)) : res j < 0 :=
    residue_odd_even_neg hs (hd ▸ hn) (roots.even_pos j) (eval_at_node_eq_zero hfac j)
  have hExists := real_affine_fractions hfac hFn roots.even_order.injective (hdJ.trans (by omega))
  let d₀ := Classical.choose hExists
  let d₁ := Classical.choose (Classical.choose_spec hExists)
  have ⟨_,hD,hR⟩ := Classical.choose_spec (Classical.choose_spec hExists)
  change ∀ x : ℝ, (∀ j, x ≠ a j) →
    J.eval x/F.eval x = d₀+d₁*x+∑ j, residue F J a j/(x-a j) at hR
  have hd₀ : F.leadingCoeff*d₀ = J.coeff (n/2) := (hD hdJ).1
  have hd₁ : d₁=0 := (hD hdJ).2
  have hc₀ : 0 ≤ d₀ := by
    have he : d₀ = c.coeff (2*(n/2)+1)/c.coeff (2*(n/2)) := by
      have hh : F.leadingCoeff = (-1)^(n/2)*c.coeff (2*(n/2)) := by
        rw [leadingCoeff, hdF, coeff_evenAxis]
      rw [hh, coeff_oddAxis] at hd₀
      have hpos := Hurwitz.hurwitz_coeff_pos hs (by rw [hc.leadingCoeff]; norm_num)
        (2*(n/2)) (by omega)
      have hpow : (-1 : ℝ)^(n/2) ≠ 0 := pow_ne_zero _ (by norm_num)
      apply (eq_div_iff hpos.ne').mpr
      apply mul_left_cancel₀ hpow
      linear_combination hd₀
    rw [he]
    exact div_nonneg (hurwitz_coeff_nonneg hc hs _) (hurwitz_coeff_nonneg hc hs _)
  refine ⟨d₀,fun j ↦ -res j,hc₀,fun j ↦ neg_pos.mpr (hre j),?_,?_⟩
  · intro x hx
    rw [hR x hx, show d₁=0 from hd₁, zero_mul, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change res j/(x-a j) = -res j/(a j-x)
    rw [← neg_sub, div_neg, neg_div]
  · intro x hx
    rw [quotient_euler_of_fractions hfac hFn hR hx, show d₁=0 from hd₁, zero_sub,
      ← Finset.sum_neg_distrib]
    simp only [neg_div, res, a]

/-- Both nominal squared-frequency pairings are strictly positive at each positive point. -/
theorem nominal_wronskians_pos {n : ℕ} {c : ℝ[X]} (hc : c.Monic)
    (hd : c.natDegree = n) (hn : 2 ≤ n) (hs : IsHurwitz c) {x : ℝ} (hx : 0 < x) :
    0 < (axisWronskian (evenAxis c) (oddAxis c)).eval x ∧
    0 < (axisWronskianOne (evenAxis c) (oddAxis c)).eval x := by
  let F := evenAxis c
  let J := oddAxis c
  let roots := axisRoots (by omega : 1 ≤ n) hc hd hs
  let a := roots.even
  by_cases hF : F.eval x=0
  · have hp := axisWronskian_sum_pos hs (by omega : 1 ≤ c.natDegree) hx.le
    have h : (axisWronskianOne F J).eval x = (axisWronskian F J).eval x := by
      simp [axisWronskianOne,hF]
    change 0 < (axisWronskian F J).eval x+(axisWronskianOne F J).eval x at hp
    rw [h] at hp ⊢
    exact ⟨by linarith only [hp],by linarith only [hp]⟩
  have ha (j : Fin (n/2)) : x ≠ a j := fun e ↦ hF (by
    rw [e]
    exact eval_at_node_eq_zero roots.even_factor j)
  let R := oddOverEven hc hd (by omega) hs roots
  have hR := R.eval_ratio x ha
  have hD := R.deriv_ratio x ha
  change J.eval x/F.eval x = R.constant+∑ j, R.mass j/(a j-x) at hR
  change (J.derivative.eval x*F.eval x-J.eval x*F.derivative.eval x)/(F.eval x)^2 =
    ∑ j, R.mass j/(x-a j)^2 at hD
  have hW₀ : (axisWronskian F J).eval x =
      x*(F.eval x)^2*(∑ j, R.mass j/(x-a j)^2) := by
    rw [← hD]
    simp only [axisWronskian, eval_sub, eval_mul, eval_euler]
    field_simp [hF]
  have hW₁ : (axisWronskianOne F J).eval x =
      (F.eval x)^2*(R.constant+∑ j, R.mass j*a j/(x-a j)^2) := by
    have he (j : Fin (n/2)) : R.mass j*a j/(x-a j)^2 =
        x*(R.mass j/(x-a j)^2)+R.mass j/(a j-x) := by
      field_simp [sub_ne_zero.mpr (ha j), sub_ne_zero.mpr (ha j).symm]
      ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum _ _ x]
    rw [show R.constant+(x*(∑ j, R.mass j/(x-a j)^2)+(∑ j, R.mass j/(a j-x))) =
        x*(∑ j, R.mass j/(x-a j)^2)+(R.constant+∑ j, R.mass j/(a j-x)) by ring,
      ← hR, ← hD]
    simp only [axisWronskianOne,axisWronskian,eval_add,eval_sub,eval_mul,eval_euler]
    field_simp [hF]
  change 0 < (axisWronskian F J).eval x ∧ 0 < (axisWronskianOne F J).eval x
  rw [hW₀,hW₁]
  have hj : Nonempty (Fin (n/2)) := ⟨⟨0, by omega⟩⟩
  have hp : 0 < x*(F.eval x)^2 := mul_pos hx (sq_pos_of_ne_zero hF)
  refine ⟨mul_pos hp ?_, mul_pos (sq_pos_of_ne_zero hF) (add_pos_of_nonneg_of_pos R.constant_nonneg ?_)⟩
  · exact Finset.sum_pos (fun j _ ↦ div_pos (R.mass_pos j)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (ha j)))) Finset.univ_nonempty
  · exact Finset.sum_pos (fun j _ ↦ div_pos (mul_pos (R.mass_pos j) (roots.even_pos j))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (ha j)))) Finset.univ_nonempty

end
end SPR.General.RadiusBound
