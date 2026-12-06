import SPR.N7.DirectPhysicalWidthTransfer
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Order.Interval.Set.Infinite

/-!
# Stationarity and strict decrease in the same physical chart

The two expressions for the flat width agree throughout the open
interval, hence their cleared polynomials agree identically. Their
derivative at the finite endpoint retains the physical missing width
coefficient and determines the sign of the residual derivative.
-/

namespace SPR.N7

open Polynomial Set
open scoped Topology

/-- Clearing the common affine denominator of the flat residual
turns the width factor into this ordinary polynomial. -/
noncomputable def directResidualWidthPolynomial (A₁ A₂ A₃ : ℝ) : ℝ[X] :=
  let J := C (1 + A₂) + C A₃ * X
  let N := X - C (A₁ + A₃) - X * J
  J ^ 2 - X * N * J - N ^ 2

/-- The polynomial reading equals the true residual width exactly
on every point of its affine domain. -/
theorem directResidualWidthPolynomial_eval {A₁ A₂ A₃ t : ℝ}
    (h : directResidualJ A₂ A₃ t ≠ 0) :
    let J := directResidualJ A₂ A₃ t
    let G := directResidualG A₁ A₂ A₃ t
    (directResidualWidthPolynomial A₁ A₂ A₃).eval t = J ^ 2 * (1 - t * G - G ^ 2) := by
  let J := directResidualJ A₂ A₃ t
  simp only [directResidualWidthPolynomial, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X]
  change J ^ 2 - t * (t - (A₁ + A₃) - t * J) * J -
      (t - (A₁ + A₃) - t * J) ^ 2 = _
  unfold directResidualG
  change _ = J ^ 2 * (1 - t * (-t + (t - A₁ - A₃) / J) -
    (-t + (t - A₁ - A₃) / J) ^ 2)
  have hJ : J ≠ 0 := h
  field_simp [hJ]
  ring

/-- The width identity on the interval extends to the underlying
polynomials and therefore determines the actual endpoint derivative. -/
theorem directPhysical_width_polynomial {h r s d μ : ℝ} {W : ℝ[X]}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d) (hμ : 0 < μ)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h) (r⁻¹ - r) d s)
    (hn : W.natDegree ≤ 3) (h₂ : W.coeff 2 = 0) (h₃ : 0 < W.coeff 3) :
    let T := directPhysicalEndpoint h
    let R := directPhysicalSymmetric h r s d
    directResidualWidthPolynomial R.1 R.2.1 R.2.2 =
      C (directPhysicalWidthScale h r s d μ) *
        directPhysicalCubic T (W.coeff 0) (W.coeff 1) (W.coeff 3) := by
  let T := directPhysicalEndpoint h
  let R := directPhysicalSymmetric h r s d
  apply eq_of_infinite_eval_eq
  apply (Set.Iio_infinite T).mono
  intro t ht
  let q := lastWordCayleyCoordinate 0 t
  have hh := hr.trans hrh
  have hi := inv_pos.mpr hh
  have hq : 0 < q := lastWordCayleyCoordinate_pos 0 t
  have hq' : q < h⁻¹ := by
    have he : lastWordCayleyFrequency 0 (h⁻¹) = T := by
      simp only [lastWordCayleyFrequency, T, directPhysicalEndpoint, zero_add, inv_inv]
    exact ((lastWordCayleyFrequency_strictMono 0).lt_iff_lt
      (show q ∈ Ioi (0 : ℝ) from hq) (show h⁻¹ ∈ Ioi (0 : ℝ) from hi)).mp
      (by rw [lastWordCayleyFrequency_coordinate, he]; exact ht)
  have hqt : q - q⁻¹ = t := by
    have he : lastWordCayleyFrequency 0 q = t := lastWordCayleyFrequency_coordinate _ _
    simpa only [lastWordCayleyFrequency, zero_add] using he
  have ⟨hu, hv⟩ := directPhysical_products_pos hr hrh hd hds hq hq'.le
  have hj := directResidualJ_pos_of_products hq hu hv
  rw [hqt] at hj
  have hv' := directPhysical_width_value hr hrh hd hds hμ hW hn h₂ h₃ hq hq'
  dsimp only at hv'
  rw [hqt] at hv'
  change (directResidualWidthPolynomial R.1 R.2.1 R.2.2).eval t =
    (C (directPhysicalWidthScale h r s d μ) * directPhysicalCubic T
      (W.coeff 0) (W.coeff 1) (W.coeff 3)).eval t
  rw [directResidualWidthPolynomial_eval hj.ne', eval_mul, eval_C]
  exact hv'

/-- The actual endpoint stationarity makes the same residual
function strictly decreasing and positive on the full preceding interval. -/
theorem directPhysical_residual_decreasing {h r s d μ : ℝ} {W : ℝ[X]}
    (hr : 0 < r) (hrh : r < h) (hh₁ : h < 1) (hd : 0 < d) (hds : s ^ 2 < 4 * d)
    (hμ : 0 < μ) (hprod : r * d < h ^ 3)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h) (r⁻¹ - r) d s)
    (hn : W.natDegree ≤ 3) (h₂ : W.coeff 2 = 0) (h₃ : 0 < W.coeff 3) :
    let T := directPhysicalEndpoint h
    let R := directPhysicalSymmetric h r s d
    StrictAntiOn (directResidualG R.1 R.2.1 R.2.2) (Iic T) ∧
      ∀ t ≤ T, 0 < directResidualG R.1 R.2.1 R.2.2 t := by
  let T := directPhysicalEndpoint h
  let R := directPhysicalSymmetric h r s d
  let J := directResidualJ R.2.1 R.2.2
  let G := directResidualG R.1 R.2.1 R.2.2
  let G' := directResidualG' R.1 R.2.1 R.2.2 T
  have hh := hr.trans hrh
  have hT : 0 ≤ T := by
    have hi := (one_lt_inv₀ hh).mpr hh₁
    unfold T directPhysicalEndpoint
    linarith only [hi, hh₁]
  obtain ⟨hR, hJ, hG⟩ := directPhysical_endpoint_reading hr hrh hd hds hprod
  change 0 < J T at hJ
  change 0 < G T at hG
  have hq : 0 < h⁻¹ := inv_pos.mpr hh
  obtain ⟨hU, hV⟩ := directPhysical_products_pos hr hrh hd hds hq (le_refl h⁻¹)
  have hwidth : 0 < 1 - T * G T - (G T) ^ 2 := by
    simpa only [G, T, directPhysicalEndpoint, inv_inv] using directResidual_widthFactor_pos hq hU hV
  have hpoly := directPhysical_width_polynomial hr hrh hd hds hμ hW hn h₂ h₃
  let P := directPhysicalWidthScale h r s d μ
  let Cb := directPhysicalCubic T (W.coeff 0) (W.coeff 1) (W.coeff 3)
  have hc : HasDerivAt (fun t ↦ P * Cb.eval t) 0 T := by
    have h := ((C P * Cb).hasDerivAt T)
    rw [show eval T (C P * Cb).derivative = 0 by
      simp [Cb, directPhysicalCubic, derivative_mul, derivative_sub, derivative_pow]]
      at h
    simpa only [eval_mul, eval_C] using h
  have hj : HasDerivAt J R.2.2 T := by
    unfold J directResidualJ
    simpa only [zero_add, mul_one] using
      (hasDerivAt_const T (1 + R.2.1)).add ((hasDerivAt_id T).const_mul R.2.2)
  have hg : HasDerivAt G G' T := directResidualG_hasDerivAt hJ.ne'
  have hder := (hj.pow 2).mul
    (((hasDerivAt_const T (1 : ℝ)).sub ((hasDerivAt_id T).mul hg)).sub (hg.pow 2))
  have hEq : (fun t ↦ P * Cb.eval t) =ᶠ[𝓝 T]
      (fun t ↦ J t ^ 2 * (1 - t * G t - (G t) ^ 2)) := by
    filter_upwards [hj.continuousAt.eventually_ne hJ.ne'] with t ht
    rw [← eval_C_mul, ← hpoly, directResidualWidthPolynomial_eval ht]
  have hder' : HasDerivAt (fun t ↦ J t ^ 2 * (1 - t * G t - (G t) ^ 2)) _ T := hder
  have hz := (hc.congr_of_eventuallyEq hEq.symm).unique hder'
  have hrel : (T + 2 * G T) * G' = 2 * (R.2.2 / J T) *
      (1 - T * G T - (G T) ^ 2) - G T := by
    have he : (2 : ℝ) * J T * R.2.2 * (1 - T * G T - (G T) ^ 2) +
        J T ^ 2 * (-G T - T * G' - 2 * G T * G') = 0 := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, one_mul, zero_sub,
        Pi.pow_apply, Pi.mul_apply, Pi.sub_apply] at hz
      linear_combination -hz
    apply eq_sub_of_add_eq
    field_simp [hJ.ne']
    apply mul_left_cancel₀ hJ.ne'
    linear_combination -he
  have hneg := directResidualG_endpoint_deriv_neg hT hR hJ hG hwidth hrel
  exact directResidualG_decreasing hR hJ hG hneg

end SPR.N7
