import SPR.N7.SinglePoleSquareRootMotion

/-!
# The exact three masses of a normalized real square

The pole denominators have signs positive, negative, positive.
With the square normalized at the last pole, their magnitudes
are proportional to the two early amplitude squares and to one.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- One fixed factor in the three masses of a normalized square. -/
noncomputable def squarePoleMassFactor (u v l m : ℝ) (i : Fin 3) : ℝ :=
  let G := singlePoleContactPair l m
  match i with
  | 0 => (u / (v - u)) ^ 2 / (G.eval 0 * (u * v))
  | 1 => ((1 - u) * (u / v)) ^ 2 / (G.eval u * (u * (v - u)))
  | 2 => (1 - v) ^ 2 / (G.eval v * (v * (v - u)))

/-- Each of the three spectral factors multiplying the square
amplitudes is positive. -/
theorem squarePoleMassFactor_pos {u v l m : ℝ}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (i : Fin 3) : 0 < squarePoleMassFactor u v l m i := by
  have huv := hul.trans (hlm.trans hmv)
  have hv₀ := hu.trans huv
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hG (t : ℝ) : (singlePoleContactPair l m).eval t = (t - l) * (t - m) := by
    simp [singlePoleContactPair]
  have hG₀ : 0 < (singlePoleContactPair l m).eval 0 := by
    rw [hG]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm)
  have hG₁ : 0 < (singlePoleContactPair l m).eval u := by
    rw [hG]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hul) (sub_neg.mpr (hul.trans hlm))
  have hG₂ : 0 < (singlePoleContactPair l m).eval v := by
    rw [hG]
    exact mul_pos (sub_pos.mpr (hlm.trans hmv)) (sub_pos.mpr hmv)
  fin_cases i
  · exact div_pos (sq_pos_of_pos (div_pos hu (sub_pos.mpr huv))) (mul_pos hG₀ (mul_pos hu hv₀))
  · exact div_pos (sq_pos_of_pos (mul_pos (sub_pos.mpr (huv.trans hv)) (div_pos hu hv₀)))
      (mul_pos hG₁ (mul_pos hu (sub_pos.mpr huv)))
  · exact div_pos (sq_pos_of_pos (sub_pos.mpr hv)) (mul_pos hG₂ (mul_pos hv₀ (sub_pos.mpr huv)))

/-- The three signed pole masses of the normalized square have
the precise dependence on the amplitude coordinate. -/
theorem singlePole_square_masses {u v l m x : ℝ} {H I : ℝ[X]}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hx : 0 < x) (hx₁ : x < 1)
    (hH : ∀ t, H.eval t = ((t - singlePoleSquareRoot u v x) / (v - singlePoleSquareRoot u v x)) ^ 2)
    (hI : ∀ t : ℝ, t = 0 ∨ t = u ∨ t = v →
      (1 - t) ^ 2 * H.eval t = ((singlePoleContactPair l m).eval t) ^ 2 * I.eval t) :
    let p : Fin 3 → ℝ := ![0, u, v]
    let c (i : Fin 3) := (singlePoleContactPair l m).eval (p i) * I.eval (p i) /
      (nodeOmit p i).eval (p i)
    c 0 = squarePoleMassFactor u v l m 0 * x ^ 2 ∧
      c 1 = -(squarePoleMassFactor u v l m 1 * (1 - x) ^ 2) ∧
      c 2 = squarePoleMassFactor u v l m 2 := by
  let p : Fin 3 → ℝ := ![0, u, v]
  let T := singlePoleReference u v
  let G := singlePoleContactPair l m
  let r := singlePoleSquareRoot u v x
  let c (i : Fin 3) := G.eval (p i) * I.eval (p i) / (nodeOmit p i).eval (p i)
  have huv := hul.trans (hlm.trans hmv)
  have hv₀ := hu.trans huv
  have hΔ := sub_pos.mpr huv
  have hp : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · exact hu
    · exact hv₀
    · exact huv
  have hT : nodeProduct p = T := by
    rw [nodeProduct, Fin.prod_univ_three]
    simp [p, T, singlePoleReference]
  have hTm : T.Monic := (monic_X.mul (monic_X_sub_C u)).mul (monic_X_sub_C v)
  have hTf : T = C T.leadingCoeff * nodeProduct p := by
    rw [hTm.leadingCoeff, map_one, one_mul, hT]
  have hDt (i : Fin 3) : (nodeOmit p i).eval (p i) = T.derivative.eval (p i) := by
    rw [derivative_at_node hTf, hTm.leadingCoeff, one_mul]
  have hD₀ : (nodeOmit p 0).eval (p 0) = u * v := by
    rw [hDt]
    simp [p, T, singlePoleReference, derivative_mul, derivative_sub]
  have hD₁ : (nodeOmit p 1).eval (p 1) = -(u * (v - u)) := by
    rw [hDt]
    simp [p, T, singlePoleReference, derivative_mul, derivative_sub]
    ring
  have hD₂ : (nodeOmit p 2).eval (p 2) = v * (v - u) := by
    rw [hDt]
    simp [p, T, singlePoleReference, derivative_mul, derivative_sub]
  have hG (t : ℝ) : G.eval t = (t - l) * (t - m) := by simp [G, singlePoleContactPair]
  have hG₀ : 0 < G.eval 0 := by
    rw [hG]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (hu.trans hul)) (sub_neg.mpr (hu.trans (hul.trans hlm)))
  have hG₁ : 0 < G.eval u := by
    rw [hG]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hul) (sub_neg.mpr (hul.trans hlm))
  have hG₂ : 0 < G.eval v := by
    rw [hG]
    exact mul_pos (sub_pos.mpr (hlm.trans hmv)) (sub_pos.mpr hmv)
  obtain ⟨hr, hru, h₀, h₁⟩ := singlePoleSquareRoot_amplitudes hu huv hx hx₁
  have hmass (i : Fin 3) (hit : p i = 0 ∨ p i = u ∨ p i = v) (hg : G.eval (p i) ≠ 0) :
      c i = ((1 - p i) ^ 2 * H.eval (p i)) / (G.eval (p i) * (nodeOmit p i).eval (p i)) := by
    unfold c
    field_simp [hg, nodeOmit_eval_ne_zero hp.injective i]
    linear_combination -(hI _ hit)
  have hz₀ : H.eval 0 = (u * x / (v - u)) ^ 2 := by
    rw [hH, zero_sub, neg_div, neg_sq]
    exact congrArg (fun t : ℝ ↦ t ^ 2) h₀
  have hz₁ : H.eval u = (u * (1 - x) / v) ^ 2 := by rw [hH, h₁]
  have hz₂ : H.eval v = 1 := by
    rw [hH, div_self (sub_pos.mpr (hru.trans huv)).ne']
    norm_num
  change c 0 = squarePoleMassFactor u v l m 0 * x ^ 2 ∧
      c 1 = -(squarePoleMassFactor u v l m 1 * (1 - x) ^ 2) ∧
      c 2 = squarePoleMassFactor u v l m 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hmass 0 (by simp [p]) hG₀.ne', hD₀]
    change (1 - 0) ^ 2 * H.eval 0 / (G.eval 0 * (u * v)) =
      (u / (v - u)) ^ 2 / (G.eval 0 * (u * v)) * x ^ 2
    rw [hz₀]
    field_simp [hG₀.ne', hu.ne', hv₀.ne', hΔ.ne'] <;> ring
  · rw [hmass 1 (by simp [p]) hG₁.ne', hD₁]
    change (1 - u) ^ 2 * H.eval u / (G.eval u * -(u * (v - u))) =
      -(((1 - u) * (u / v)) ^ 2 / (G.eval u * (u * (v - u))) * (1 - x) ^ 2)
    rw [hz₁]
    field_simp [hG₁.ne', hu.ne', hv₀.ne', hΔ.ne'] <;> ring
  · rw [hmass 2 (by simp [p]) hG₂.ne', hD₂]
    change (1 - v) ^ 2 * H.eval v / (G.eval v * (v * (v - u))) = _
    rw [hz₂, mul_one]
    rfl

end SPR.N7
