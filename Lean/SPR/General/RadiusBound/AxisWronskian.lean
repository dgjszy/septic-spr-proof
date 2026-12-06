import SPR.General.RadiusBound.AxisRoots
import SPR.General.RadiusBound.PartialFractions
import SPR.Polytope.DegreeLift.Derivative

/-!
# Wronskians and the signs of genuine Hurwitz residues

The strict positive real logarithmic derivative of a Hurwitz polynomial
determines the residue signs at its parity roots. This works for centers
and for every actual stable box endpoint.
-/
namespace SPR.General.RadiusBound

open Polynomial Complex
noncomputable section

/-- The squared-frequency Euler derivative. -/
def euler (p : ℝ[X]) : ℝ[X] := X*p.derivative

theorem eval_euler (p : ℝ[X]) (x : ℝ) : (euler p).eval x = x*p.derivative.eval x := by
  simp [euler]

/-- The two nominal Wronskian pairings before averaging with a parameter. -/
def axisWronskian (F J : ℝ[X]) : ℝ[X] := F*euler J-J*euler F

/-- The other pairing includes the extra factor of squared frequency in the odd axis. -/
def axisWronskianOne (F J : ℝ[X]) : ℝ[X] := axisWronskian F J+F*J

theorem coeff_euler (p : ℝ[X]) (j : ℕ) : (euler p).coeff j = p.coeff j*(j : ℝ) := by
  cases j with
  | zero => simp [euler]
  | succ j => rw [euler, mul_comm X, coeff_mul_X, coeff_derivative]; push_cast; ring

theorem evenAxis_derivative (p : ℝ[X]) :
    evenAxis p.derivative = oddAxis p+C 2*euler (oddAxis p) := by
  ext j
  rw [coeff_evenAxis, coeff_add, coeff_C_mul, coeff_oddAxis, coeff_euler, coeff_oddAxis,
    coeff_derivative]
  push_cast
  ring

theorem oddAxis_derivative (p : ℝ[X]) :
    oddAxis p.derivative = C (-2)*(evenAxis p).derivative := by
  ext j
  rw [coeff_oddAxis, coeff_C_mul, coeff_derivative, coeff_derivative, coeff_evenAxis,
    pow_succ]
  rw [show 2*j+1+1=2*(j+1) by omega]
  push_cast
  ring

/-- The actual logarithmic derivative gives strict positivity of the average
of the two pairing polynomials at every nonnegative squared frequency. -/
theorem axisWronskian_sum_pos {p : ℝ[X]} (hs : IsHurwitz p) (hn : 1 ≤ p.natDegree)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < (axisWronskian (evenAxis p) (oddAxis p)).eval x+
      (axisWronskianOne (evenAxis p) (oddAxis p)).eval x := by
  let w := Real.sqrt x
  have hw : w^2=x := Real.sq_sqrt hx
  have h := SPR.Polytope.DegreeLift.derivative_spr hs hn w
  have hratio := Segment.real_ratio p p.derivative w
  have ha : 0 < normSq (Segment.value p (Complex.I*(w : ℂ))) :=
    normSq_pos.mpr (Segment.value_ne_zero hs (by simp))
  change 0 < ((Segment.value p.derivative (Complex.I*(w : ℂ))) /
    Segment.value p (Complex.I*(w : ℂ))).re at h
  rw [hratio] at h
  have hp := (div_pos_iff_of_pos_right ha).mp h
  rw [pairing_axes, hw, evenAxis_derivative, oddAxis_derivative] at hp
  simp only [eval_add, eval_mul, eval_C, eval_euler] at hp
  simp only [axisWronskian, axisWronskianOne, eval_sub, eval_add, eval_mul, eval_euler]
  linarith only [hp]

/-- At an even root the odd/even physical residue is strictly negative. -/
theorem residue_odd_even_neg {p : ℝ[X]} (hs : IsHurwitz p) (hn : 1 ≤ p.natDegree)
    {x : ℝ} (hx : 0 < x) (hr : (evenAxis p).eval x = 0) :
    (oddAxis p).eval x/(evenAxis p).derivative.eval x < 0 := by
  have hp := axisWronskian_sum_pos hs hn hx.le
  simp [axisWronskian, axisWronskianOne, eval_euler, hr] at hp
  have hh : (oddAxis p).eval x * (evenAxis p).derivative.eval x < 0 := by
    have hh : 0 < (-2*x)*((oddAxis p).eval x * (evenAxis p).derivative.eval x) := by
      linarith only [hp]
    exact (mul_pos_iff.mp hh).resolve_left (fun h ↦ (by linarith only [h.1,hx] : False)) |>.2
  rw [div_eq_mul_inv]
  rcases mul_neg_iff.mp hh with hh | hh
  · exact mul_neg_of_pos_of_neg hh.1 (inv_lt_zero.mpr hh.2)
  · exact mul_neg_of_neg_of_pos hh.1 (inv_pos.mpr hh.2)

/-- At an odd root the even/odd physical residue is strictly positive. -/
theorem residue_even_odd_pos {p : ℝ[X]} (hs : IsHurwitz p) (hn : 1 ≤ p.natDegree)
    {x : ℝ} (hx : 0 < x) (hr : (oddAxis p).eval x = 0) :
    0 < (evenAxis p).eval x/(oddAxis p).derivative.eval x := by
  have hp := axisWronskian_sum_pos hs hn hx.le
  simp [axisWronskian, axisWronskianOne, eval_euler, hr] at hp
  have hh : 0 < (evenAxis p).eval x * (oddAxis p).derivative.eval x := by
    have hh : 0 < (2*x)*((evenAxis p).eval x * (oddAxis p).derivative.eval x) := by
      linarith only [hp]
    exact (mul_pos_iff.mp hh).resolve_right (fun h ↦ (by linarith only [h.1,hx] : False)) |>.2
  rw [div_eq_mul_inv]
  rcases mul_pos_iff.mp hh with hh | hh
  · exact mul_pos hh.1 (inv_pos.mpr hh.2)
  · exact mul_pos_of_neg_of_neg hh.1 (inv_lt_zero.mpr hh.2)

end
end SPR.General.RadiusBound
