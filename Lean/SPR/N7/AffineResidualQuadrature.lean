import SPR.General.ContactQuadrature
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.IntervalCases

/-!
# Five-node quadrature for the two affine residuals

The saturated seventh-order contact cells use a quadratic with positive
roots multiplied by the geometric mean of two nonnegative affine functions.
Its fourth derivative is nonpositive on the positive axis. The finite
quadrature then follows from Rolle, including when a residual is constant.
-/

namespace SPR.N7

open Polynomial Real
open SPR.General

noncomputable section

private def affine (a b x : ℝ) : ℝ := a * x + b
private def logSlope (a b x : ℝ) : ℝ := a / affine a b x
private def residualMean (a b c d x : ℝ) : ℝ := √(affine a b x * affine c d x)

private def fourthCoefficient (u v : ℝ) : ℝ :=
  (15 / 4) * (u ^ 2 + v ^ 2) + (9 / 2) * u * v

private def meanDerivative (a b c d : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let u := logSlope a b x
  let v := logSlope c d x
  let J := residualMean a b c d x
  match k with
  | 0 => J
  | 1 => ((u + v) / 2) * J
  | 2 => -((u - v) ^ 2 / 4) * J
  | 3 => (3 / 8) * (u - v) ^ 2 * (u + v) * J
  | _ => -((u - v) ^ 2 / 4) * fourthCoefficient u v * J

private theorem hasDerivAt_affine (a b x : ℝ) : HasDerivAt (affine a b) a x := by
  change HasDerivAt (fun t : ℝ ↦ a * t + b) a x
  simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul a).add_const b

private theorem hasDerivAt_logSlope {a b x : ℝ} (h : affine a b x ≠ 0) :
    HasDerivAt (logSlope a b) (-(logSlope a b x) ^ 2) x := by
  convert (hasDerivAt_const x a).div (hasDerivAt_affine a b x) h using 1
  simp only [logSlope, zero_mul, zero_sub]
  rw [div_pow, neg_div]
  ring

private theorem hasDerivAt_residualMean {a b c d x : ℝ}
    (hA : 0 < affine a b x) (hB : 0 < affine c d x) :
    HasDerivAt (residualMean a b c d)
      (((logSlope a b x + logSlope c d x) / 2) * residualMean a b c d x) x := by
  have h₀ := mul_pos hA hB
  have hJ : 0 < residualMean a b c d x := Real.sqrt_pos.mpr h₀
  have hJ₂ : residualMean a b c d x ^ 2 = affine a b x * affine c d x :=
    Real.sq_sqrt h₀.le
  have h := (Real.hasDerivAt_sqrt h₀.ne').comp x
    ((hasDerivAt_affine a b x).mul (hasDerivAt_affine c d x))
  change HasDerivAt (residualMean a b c d)
    (1 / (2 * residualMean a b c d x) * (a * affine c d x + affine a b x * c)) x at h
  convert h using 1
  unfold logSlope
  field_simp [hA.ne', hB.ne', hJ.ne']
  linear_combination (a * affine c d x + c * affine a b x) * hJ₂

private theorem hasDerivAt_meanDerivative {a b c d x : ℝ}
    (hA : 0 < affine a b x) (hB : 0 < affine c d x)
    (k : ℕ) (hk : k < 4) :
    HasDerivAt (meanDerivative a b c d k) (meanDerivative a b c d (k + 1) x) x := by
  have hu := hasDerivAt_logSlope hA.ne'
  have hv := hasDerivAt_logSlope hB.ne'
  have hJ := hasDerivAt_residualMean hA hB
  interval_cases k
  · exact hJ
  · convert ((hu.add hv).div_const 2).mul hJ using 1
    simp only [meanDerivative, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring
  · convert (((hu.sub hv).pow 2).div_const 4).neg.mul hJ using 1
    simp only [meanDerivative, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring
  · convert ((((hu.sub hv).pow 2).const_mul (3 / 8)).mul (hu.add hv)).mul hJ using 1
    simp only [meanDerivative, fourthCoefficient, Pi.add_apply, Pi.sub_apply,
      Pi.pow_apply, Pi.mul_apply]
    ring

private def rootQuadratic (p q x : ℝ) : ℝ := (x - p) * (x - q)
private def rootQuadraticSlope (p q x : ℝ) : ℝ := (x - p) + (x - q)

private def residualProductDerivative (a b c d p q : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let F := rootQuadratic p q x
  let V := rootQuadraticSlope p q x
  let J (j : ℕ) := meanDerivative a b c d j x
  match k with
  | 0 => F * J 0
  | 1 => V * J 0 + F * J 1
  | 2 => 2 * J 0 + 2 * V * J 1 + F * J 2
  | 3 => 6 * J 1 + 3 * V * J 2 + F * J 3
  | _ => 12 * J 2 + 4 * V * J 3 + F * J 4

private theorem hasDerivAt_residualProductDerivative {a b c d p q x : ℝ}
    (hA : 0 < affine a b x) (hB : 0 < affine c d x) (k : ℕ) (hk : k < 4) :
    HasDerivAt (residualProductDerivative a b c d p q k)
      (residualProductDerivative a b c d p q (k + 1) x) x := by
  have hp := (hasDerivAt_id x).sub_const p
  have hq := (hasDerivAt_id x).sub_const q
  have hF : HasDerivAt (rootQuadratic p q) (rootQuadraticSlope p q x) x := by
    simpa [rootQuadratic, rootQuadraticSlope, add_comm] using hp.mul hq
  have hV : HasDerivAt (rootQuadraticSlope p q) 2 x := by
    convert hp.add hq using 1 <;> norm_num [rootQuadraticSlope]
  have hJ := hasDerivAt_meanDerivative hA hB
  have h0 := hJ 0 (by decide)
  have h1 := hJ 1 (by decide)
  have h2 := hJ 2 (by decide)
  have h3 := hJ 3 (by decide)
  interval_cases k
  · exact hF.mul h0
  · convert (hV.mul h0).add (hF.mul h1) using 1
    dsimp only [residualProductDerivative]
    ring
  · convert ((h0.const_mul 2).add ((hV.const_mul 2).mul h1)).add (hF.mul h2) using 1
    dsimp only [residualProductDerivative]
    ring
  · convert ((h1.const_mul 6).add ((hV.const_mul 3).mul h2)).add (hF.mul h3) using 1
    dsimp only [residualProductDerivative]
    ring

private theorem residualBracket_nonneg {x p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hxu : x * u ≤ 1) (hxv : x * v ≤ 1) :
    0 ≤ 12 - 6 * rootQuadraticSlope p q x * (u + v) +
      rootQuadratic p q x * fourthCoefficient u v := by
  have h₁ := sub_nonneg.mpr hxu
  have h₂ := sub_nonneg.mpr hxv
  have hK : 0 ≤ fourthCoefficient u v := by unfold fourthCoefficient; positivity
  have hlin : 0 ≤ 6 * (u + v) - x * fourthCoefficient u v := by
    unfold fourthCoefficient
    nlinarith only [mul_nonneg hu h₁, mul_nonneg hv h₂, mul_nonneg hu h₂, mul_nonneg hv h₁]
  calc
    _ ≤ (15 / 4 : ℝ) * ((1 - x * u) ^ 2 + (1 - x * v) ^ 2) +
        (9 / 2) * (1 - x * u) * (1 - x * v) +
        (p + q) * (6 * (u + v) - x * fourthCoefficient u v) +
        (p * q) * fourthCoefficient u v := by positivity
    _ = _ := by simp only [rootQuadraticSlope, rootQuadratic, fourthCoefficient]; ring

private theorem logSlope_bounds {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < affine a b x) : 0 ≤ logSlope a b x ∧ x * logSlope a b x ≤ 1 := by
  refine ⟨div_nonneg ha h.le, ?_⟩
  rw [logSlope, ← mul_div_assoc, div_le_one h]
  dsimp [affine]
  linarith

private theorem residualProductDerivative_four_nonpos {a b c d p q x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hA : 0 < affine a b x) (hB : 0 < affine c d x) :
    residualProductDerivative a b c d p q 4 x ≤ 0 := by
  let u := logSlope a b x
  let v := logSlope c d x
  obtain ⟨hu, hxu⟩ := logSlope_bounds ha hb hA
  obtain ⟨hv, hxv⟩ := logSlope_bounds hc hd hB
  have hbr := residualBracket_nonneg hp hq hu hv hxu hxv
  have hJ : 0 ≤ residualMean a b c d x := Real.sqrt_nonneg _
  calc
    _ = -((u - v) ^ 2 / 4) * residualMean a b c d x *
        (12 - 6 * rootQuadraticSlope p q x * (u + v) +
          rootQuadratic p q x * fourthCoefficient u v) := by
      simp only [residualProductDerivative, meanDerivative, u, v]
      ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hJ) hbr

/-- The five-node Lagrange quadrature of a positive-root quadratic times
the geometric mean of two nonnegative affine residuals is nonpositive. -/
theorem affine_residual_contact_quadrature_nonpos {a b c d p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hAB : 0 < a + b) (hCD : 0 < c + d) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {t : Fin 5 → ℝ} (ht : StrictMono t) (ht₀ : ∀ i, 0 < t i) :
    ∑ i, (((t i - p) * (t i - q)) * √((a * t i + b) * (c * t i + d))) /
      nodeDenominator t i ≤ 0 := by
  have happ {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) (hx : 0 < x) :
      0 < affine u v x := by
    by_cases hu₀ : u = 0
    · simpa [affine, hu₀] using huv
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu (Ne.symm hu₀)) hx) hv
  exact contact_quadrature_nonpos (m := 4) (f := residualProductDerivative a b c d p q)
    (fun k hk x hx ↦ hasDerivAt_residualProductDerivative (happ ha hb hAB hx)
      (happ hc hd hCD hx) k hk)
    (fun x hx ↦ residualProductDerivative_four_nonpos ha hb hc hd hp hq
      (happ ha hb hAB hx) (happ hc hd hCD hx))
    ht ht₀

/-- For the five alternating nodes of the two-center quadrature, positivity
at the first, third and fifth nodes forces a strictly positive weighted
sum at the two remaining nodes with their signs reversed. -/
theorem affine_residual_two_center_sum_pos {a b c d p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hAB : 0 < a + b) (hCD : 0 < c + d) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {t : Fin 5 → ℝ} (ht : StrictMono t) (ht₀ : ∀ i, 0 < t i)
    (h0 : 0 < (t 0 - p) * (t 0 - q))
    (h2 : 0 < (t 2 - p) * (t 2 - q))
    (h4 : 0 < (t 4 - p) * (t 4 - q)) :
    let g (x : ℝ) := (x - p) * (x - q) * √((a * x + b) * (c * x + d))
    0 < -(g (t 1) / nodeDenominator t 1) - (g (t 3) / nodeDenominator t 3) := by
  let g (x : ℝ) := (x - p) * (x - q) * √((a * x + b) * (c * x + d))
  have hqsum : ∑ i, g (t i) / nodeDenominator t i ≤ 0 :=
    affine_residual_contact_quadrature_nonpos ha hb hc hd hAB hCD hp hq ht ht₀
  rw [Fin.sum_univ_five] at hqsum
  have hL {x u v : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
      0 < u * x + v := by
    by_cases he : u = 0
    · simpa [he] using huv
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu (Ne.symm he)) hx) hv
  have hg (i : Fin 5) (hi : 0 < (t i - p) * (t i - q)) : 0 < g (t i) :=
    mul_pos hi (sqrt_pos.mpr (mul_pos (hL (ht₀ i) ha hb hAB) (hL (ht₀ i) hc hd hCD)))
  have hres0 : 0 < g (t 0) / nodeDenominator t 0 :=
    div_pos (hg 0 h0) (by simpa using (show 0 < (1 : ℝ) * nodeDenominator t 0 from by
      convert signed_nodeDenominator_pos ht 0 using 1 <;> norm_num))
  have hres2 : 0 < g (t 2) / nodeDenominator t 2 :=
    div_pos (hg 2 h2) (by simpa using (show 0 < (1 : ℝ) * nodeDenominator t 2 from by
      convert signed_nodeDenominator_pos ht 2 using 1 <;> norm_num))
  have hres4 : 0 < g (t 4) / nodeDenominator t 4 :=
    div_pos (hg 4 h4) (by simpa using (show 0 < (1 : ℝ) * nodeDenominator t 4 from by
      convert signed_nodeDenominator_pos ht 4 using 1 <;> norm_num))
  change 0 < -(g (t 1) / nodeDenominator t 1) - (g (t 3) / nodeDenominator t 3)
  linarith

end

end SPR.N7
