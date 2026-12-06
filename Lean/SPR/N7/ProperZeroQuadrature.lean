import SPR.N7.AffineResidualQuadrature
import SPR.General.RadiusBound.PartialFractions

/-!
# The signed saturated two-pole comparison

The five-node quadrature controls both signs of the common square-root
value of two saturated spectra at the reference poles. The comparison
is stated on the actual rational pencil and retains the sign of that
square-root branch.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The monic denominator of a two-pole quotient. -/
def polePencil (e f : ℝ) : ℝ[X] := (X - C e) * (X - C f)

private theorem negativeQuadratic_ratio {D : ℝ[X]} (hd : D.natDegree ≤ 2)
    (hl : D.coeff 2 = -1) {e f t : ℝ} (hef : e ≠ f) (hte : t ≠ e) (htf : t ≠ f) :
    D.eval t / (polePencil e f).eval t =
      -1 + D.eval e / ((e - f) * (t - e)) + D.eval f / ((f - e) * (t - f)) := by
  have heval (x : ℝ) : D.eval x = D.coeff 0 + D.coeff 1 * x - x ^ 2 := by
    rw [eval_eq_sum_range' (show D.natDegree < 3 by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, hl, neg_one_mul, sub_eq_add_neg]
  rw [heval t, heval e, heval f]
  simp only [polePencil, eval_mul, eval_sub, eval_X, eval_C]
  field_simp [sub_ne_zero.mpr hef, sub_ne_zero.mpr hef.symm,
    sub_ne_zero.mpr hte, sub_ne_zero.mpr htf]
  ring

private theorem five_node_odd_denominator {t : Fin 5 → ℝ} (i : Fin 2) :
    let e := t 1
    let f := t 3
    let W := (X - C (t 0)) * (X - C (t 2)) * (X - C (t 4))
    nodeDenominator t (if i = 0 then 1 else 3) =
      (if i = 0 then e - f else f - e) * W.eval (if i = 0 then e else f) := by
  dsimp only
  let e := t 1
  let f := t 3
  let W : ℝ[X] := (X - C (t 0)) * (X - C (t 2)) * (X - C (t 4))
  have hm : (polePencil e f * W).Monic :=
    ((monic_X_sub_C e).mul (monic_X_sub_C f)).mul
      (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _))
  have hp : polePencil e f * W = C (polePencil e f * W).leadingCoeff * nodeProduct t := by
    rw [hm.leadingCoeff, C_1, one_mul, nodeProduct, Fin.prod_univ_five]
    dsimp only [polePencil, e, f, W]
    ring
  have hdd (j : Fin 5) :
      (polePencil e f * W).derivative.eval (t j) = nodeDenominator t j := by
    rw [derivative_at_node hp, hm.leadingCoeff, one_mul, eval_nodeOmit]
    rfl
  fin_cases i
  · change nodeDenominator t 1 = (e - f) * W.eval e
    rw [← hdd 1]
    simp only [polePencil, derivative_mul, eval_add, eval_mul, derivative_sub,
      derivative_X, derivative_C, sub_zero, eval_one, one_mul, mul_one, eval_sub,
      eval_X, eval_C, e, sub_self, zero_mul, zero_add, mul_zero, add_zero]
  · change nodeDenominator t 3 = (f - e) * W.eval f
    rw [← hdd 3]
    simp only [polePencil, derivative_mul, eval_add, eval_mul, derivative_sub,
      derivative_X, derivative_C, sub_zero, eval_one, one_mul, mul_one, eval_sub,
      eval_X, eval_C, f, sub_self, zero_mul, zero_add, mul_zero, add_zero]

/-- Saturated residuals with either common square-root sign give a strict
signed decrease of the reference quadratic ratio between the two selected
contacts. The first, third and fifth nodes are the three pencil zeros. -/
theorem signed_saturated_ratio_comparison {t : Fin 5 → ℝ} (ht : StrictMono t)
    (ht₀ : ∀ i, 0 < t i) {a b c d p q u v H σ : ℝ} {D : ℝ[X]}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hAB : 0 < a + b) (hCD : 0 < c + d) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h0 : 0 < (t 0 - p) * (t 0 - q))
    (h2 : 0 < (t 2 - p) * (t 2 - q))
    (h4 : 0 < (t 4 - p) * (t 4 - q))
    (hD : D.natDegree ≤ 2) (hD₂ : D.coeff 2 = -1) (hH : 0 < H) (hσ : σ ≠ 0)
    (huv : u < v) (hu₁ : u ≠ t 1) (hv₁ : v ≠ t 1) (hu₃ : u ≠ t 3) (hv₃ : v ≠ t 3)
    (hroot : let W := (X - C (t 0)) * (X - C (t 2)) * (X - C (t 4))
      let g (z : ℝ) := (z - p) * (z - q) * Real.sqrt ((a * z + b) * (c * z + d))
      ∀ z ∈ ({t 1, t 3} : Set ℝ),
        D.eval z * W.eval z * H = -σ * g z * (z - u) * (z - v)) :
    0 < σ * (D.eval u / (polePencil (t 1) (t 3)).eval u -
      D.eval v / (polePencil (t 1) (t 3)).eval v) := by
  let e := t 1
  let f := t 3
  let W : ℝ[X] := (X - C (t 0)) * (X - C (t 2)) * (X - C (t 4))
  let g (z : ℝ) := (z - p) * (z - q) * Real.sqrt ((a * z + b) * (c * z + d))
  have hef : e ≠ f := (ht (by decide : (1 : Fin 5) < 3)).ne
  have hde : nodeDenominator t 1 = (e - f) * W.eval e :=
    five_node_odd_denominator (t := t) 0
  have hdf : nodeDenominator t 3 = (f - e) * W.eval f :=
    five_node_odd_denominator (t := t) 1
  have hWe : W.eval e ≠ 0 := by
    intro he
    exact (nodeDenominator_ne_zero ht.injective 1) (by rw [hde, he, mul_zero])
  have hWf : W.eval f ≠ 0 := by
    intro hf
    exact (nodeDenominator_ne_zero ht.injective 3) (by rw [hdf, hf, mul_zero])
  have hDformula (z : ℝ) (hz : z ∈ ({e, f} : Set ℝ)) (hW : W.eval z ≠ 0) :
      D.eval z = -σ / H * g z * (z - u) * (z - v) / W.eval z := by
    apply (eq_div_iff hW).mpr
    apply (mul_right_cancel₀ hH.ne')
    have hh := hroot z hz
    change D.eval z * W.eval z * H = -σ * g z * (z - u) * (z - v) at hh
    calc
      _ = -σ * g z * (z - u) * (z - v) := hh
      _ = _ := by field_simp [hH.ne']
  have hdiff (z y : ℝ) (hz : z ∈ ({e, f} : Set ℝ)) (hW : W.eval z ≠ 0)
      (hzy : z ≠ y) (hul : u ≠ z) (hvl : v ≠ z) :
      D.eval z / ((z - y) * (u - z)) - D.eval z / ((z - y) * (v - z)) =
        σ / H * (v - u) * (-(g z / ((z - y) * W.eval z))) := by
    rw [hDformula z hz hW]
    field_simp [hW, hH.ne', sub_ne_zero.mpr hzy, sub_ne_zero.mpr hul, sub_ne_zero.mpr hvl]
    ring
  have hE := hdiff e f (by simp) hWe hef hu₁ hv₁
  have hF := hdiff f e (by simp) hWf hef.symm hu₃ hv₃
  have hpos : 0 < -(g e / ((e - f) * W.eval e)) - (g f / ((f - e) * W.eval f)) := by
    rw [← hde, ← hdf]
    exact affine_residual_two_center_sum_pos ha hb hc hd hAB hCD hp hq ht ht₀ h0 h2 h4
  change 0 < σ * (D.eval u / (polePencil e f).eval u - D.eval v / (polePencil e f).eval v)
  rw [negativeQuadratic_ratio hD hD₂ hef hu₁ hu₃, negativeQuadratic_ratio hD hD₂ hef hv₁ hv₃]
  have heq : σ * ((-1 + D.eval e / ((e - f) * (u - e)) +
      D.eval f / ((f - e) * (u - f))) -
      (-1 + D.eval e / ((e - f) * (v - e)) + D.eval f / ((f - e) * (v - f)))) =
      (σ ^ 2 / H) * (v - u) *
        (-(g e / ((e - f) * W.eval e)) - (g f / ((f - e) * W.eval f))) := by
    linear_combination σ * hE + σ * hF
  rw [heq]
  exact mul_pos (mul_pos (div_pos (sq_pos_of_ne_zero hσ) hH) (sub_pos.mpr huv)) hpos

end

end SPR.N7
