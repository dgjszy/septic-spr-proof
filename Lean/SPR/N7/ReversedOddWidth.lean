import SPR.N7.CubicWidthHermite
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Derivative allowance for a reversed odd width

In the reversed zero-end case, the odd width can have cubic degree.
Nonnegative coefficients couple the logarithmic derivatives at the
two upper contact positions. The quadratic part of the coefficient
expansion involving the constant and cubic terms handles the only
potentially negative mixed coefficient.
-/

namespace SPR.N7

open Polynomial

private theorem width_end_mass_nonneg {ρ u z : ℝ}
    (hρ : 1 ≤ ρ) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    0 ≤ (ρ + 8) * u ^ 2 + (4 * ρ + ρ ^ 4 - 4 * ρ ^ 3 + 8) * u * z +
      4 * ρ ^ 3 * (ρ - 1) * z ^ 2 := by
  have hρ₀ : 0 ≤ ρ := by linarith
  have hs : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  by_cases hl : ρ ≤ 3 / 2
  · let x := ρ - 1
    have hx : 0 ≤ x := hs
    have hx' : x ≤ 1 / 2 := by dsimp [x]; linarith
    have hsq : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hx hx' 2
    have hmiddle : 0 ≤ 4 * ρ + ρ ^ 4 - 4 * ρ ^ 3 + 8 := by
      have he : 4 * ρ + ρ ^ 4 - 4 * ρ ^ 3 + 8 = 9 - 4 * x - 6 * x ^ 2 + x ^ 4 := by
        dsimp [x]
        ring
      rw [he]
      linarith [pow_nonneg hx 4]
    positivity
  · have hlarge : 3 / 2 ≤ ρ := le_of_lt (lt_of_not_ge hl)
    have hfact : ρ ^ 4 - 4 * ρ ^ 3 + 27 = (ρ - 3) ^ 2 * (ρ ^ 2 + 2 * ρ + 3) := by ring
    have hmid : -13 ≤ 4 * ρ + ρ ^ 4 - 4 * ρ ^ 3 + 8 := by
      have hprod : 0 ≤ (ρ - 3) ^ 2 * (ρ ^ 2 + 2 * ρ + 3) := by positivity
      linarith
    have hcub : (3 / 2 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) hlarge 3
    have htop : 6 ≤ 4 * ρ ^ 3 * (ρ - 1) := by
      have hmul := mul_le_mul hcub (show (1 / 2 : ℝ) ≤ ρ - 1 by linarith)
        (by norm_num) (pow_nonneg hρ₀ 3)
      norm_num at hmul
      linarith
    have hcharge : 0 ≤ 9 * u ^ 2 - 13 * u * z + 6 * z ^ 2 := by
      nlinarith only [sq_nonneg (3 * u - (13 / 6 : ℝ) * z), sq_nonneg z]
    have h₁ := mul_le_mul_of_nonneg_right (show (9 : ℝ) ≤ ρ + 8 by linarith) (sq_nonneg u)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmid hu) hz
    have h₃ := mul_le_mul_of_nonneg_right htop (sq_nonneg z)
    linarith

private theorem width_mass_nonneg {ρ u v w z : ℝ} (hρ : 1 ≤ ρ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ ρ * (u + 2 * v + 3 * w + 4 * z) * (u + v * ρ + w * ρ ^ 2 + z * ρ ^ 3) +
      4 * (u + v + w + z) * (2 * u + v * ρ - z * ρ ^ 3) := by
  have hρ₀ : 0 ≤ ρ := by linarith
  let x := ρ - 1
  have hx : 0 ≤ x := sub_nonneg.mpr hρ
  have hcross : 2 * ρ ^ 4 + 4 * ρ ^ 2 + 4 * ρ - 4 * ρ ^ 3 =
      2 * ρ * (x ^ 3 + x ^ 2 + x + 3) := by
    dsimp [x]
    ring
  let A := (ρ + 8) * u ^ 2 + (4 * ρ + ρ ^ 4 - 4 * ρ ^ 3 + 8) * u * z +
    4 * ρ ^ 3 * (ρ - 1) * z ^ 2
  let B := (ρ ^ 2 + 6 * ρ + 8) * u * v + (ρ ^ 3 + 3 * ρ + 8) * u * w +
    (2 * ρ ^ 2 + 4 * ρ) * v ^ 2 + (2 * ρ ^ 3 + 3 * ρ ^ 2 + 4 * ρ) * v * w +
    (2 * ρ ^ 4 + 4 * ρ ^ 2 + 4 * ρ - 4 * ρ ^ 3) * v * z +
    3 * ρ ^ 3 * w ^ 2 + 3 * ρ ^ 4 * w * z
  have hA : 0 ≤ A := width_end_mass_nonneg hρ hu hz
  have hB : 0 ≤ B := by
    unfold B
    rw [hcross]
    positivity
  convert add_nonneg hA hB using 1
  dsimp only [A, B]
  ring

private theorem eval_width_derivative {V : ℝ[X]} (hd : V.natDegree ≤ 3) (x : ℝ) :
    x * V.derivative.eval x =
      V.coeff 1 * x + 2 * V.coeff 2 * x ^ 2 + 3 * V.coeff 3 * x ^ 3 := by
  rw [eval_cubicWidth_derivative hd]
  ring

/-- A nonnegative-coefficient width of degree at most three satisfies
the coupled early and late logarithmic derivative inequality used in
the reversed zero-end case. The assumptions permit zero coefficients. -/
theorem reversed_oddWidth_logDerivative_charge {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hCoeff : ∀ j, 0 ≤ V.coeff j) {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c)
    (hVb : 0 < V.eval b) (hVc : 0 < V.eval c) :
    4 * (c * V.derivative.eval c / V.eval c - 2) ≤
      c / b * (1 + b * V.derivative.eval b / V.eval b) := by
  let ρ := c / b
  let u := V.coeff 0
  let v := V.coeff 1 * b
  let w := V.coeff 2 * b ^ 2
  let z := V.coeff 3 * b ^ 3
  have hρ : 1 ≤ ρ := (le_div_iff₀ hb).mpr (by simpa using hbc)
  have hc : c = ρ * b := (div_mul_cancel₀ c hb.ne').symm
  have hB : V.eval b = u + v + w + z := eval_width_degree_three hd b
  have hC : V.eval c = u + v * ρ + w * ρ ^ 2 + z * ρ ^ 3 := by
    rw [eval_width_degree_three hd, hc]
    dsimp only [u, v, w, z]
    ring
  have hDb : b * V.derivative.eval b = v + 2 * w + 3 * z := by
    rw [eval_width_derivative hd]
    dsimp only [v, w, z]
    ring
  have hDc : c * V.derivative.eval c = v * ρ + 2 * w * ρ ^ 2 + 3 * z * ρ ^ 3 := by
    rw [eval_width_derivative hd, hc]
    dsimp only [v, w, z]
    ring
  have h := width_mass_nonneg hρ (hCoeff 0) (mul_nonneg (hCoeff 1) hb.le)
    (mul_nonneg (hCoeff 2) (pow_nonneg hb.le 2)) (mul_nonneg (hCoeff 3) (pow_nonneg hb.le 3))
  change 4 * (c * V.derivative.eval c / V.eval c - 2) ≤
    ρ * (1 + b * V.derivative.eval b / V.eval b)
  field_simp [hVb.ne', hVc.ne']
  rw [hB, hC, hDb, hDc]
  linarith only [h]

/-- The early and late derivative allowances pay for the sum of
the two contact charges whenever the late quadratic weight is at
most four times the early one. The coordinates here are measured
from the physical origin. -/
theorem reversed_oddWidth_two_contact_charge {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hCoeff : ∀ j, 0 ≤ V.coeff j) {b c Mb Mc qb qc : ℝ}
    (hb : 0 < b) (hbc : b ≤ c) (hVb : 0 < V.eval b) (hVc : 0 < V.eval c)
    (hqb : 0 < qb) (hqc : 0 ≤ qc) (hweight : qc ≤ 4 * qb)
    (hEarly : (1 + b * V.derivative.eval b / V.eval b) / (2 * b) < Mb)
    (hLate : (2 - c * V.derivative.eval c / V.eval c) / 2 < c * Mc) :
    0 < qb * Mb + qc * Mc := by
  let jb := b * V.derivative.eval b / V.eval b
  let jc := c * V.derivative.eval c / V.eval c
  have hc : 0 < c := hb.trans_le hbc
  have hjb : 0 ≤ jb := by
    unfold jb
    rw [eval_width_derivative hd]
    have h1 := hCoeff 1
    have h2 := hCoeff 2
    have h3 := hCoeff 3
    positivity
  have hMb : 0 < Mb :=
    (div_pos (by change 0 < 1 + jb; linarith) (mul_pos (by norm_num) hb)).trans hEarly
  by_cases hMc : 0 ≤ Mc
  · exact add_pos_of_pos_of_nonneg (mul_pos hqb hMb) (mul_nonneg hqc hMc)
  · have hE : 1 + jb < 2 * b * Mb := by
      have h := (div_lt_iff₀ (show 0 < 2 * b by positivity)).mp hEarly
      change 1 + jb < Mb * (2 * b) at h
      linarith
    have hL : 2 - jc < 2 * c * Mc := by
      change (2 - jc) / 2 < c * Mc at hLate
      linarith
    have hjoint : 4 * (jc - 2) < 2 * c * Mb := by
      calc
        4 * (jc - 2) ≤ c / b * (1 + jb) :=
          reversed_oddWidth_logDerivative_charge hd hCoeff hb hbc hVb hVc
        _ < c / b * (2 * b * Mb) := mul_lt_mul_of_pos_left hE (div_pos hc hb)
        _ = 2 * c * Mb := by field_simp
    have hsum : 0 < (2 * c) * (Mb + 4 * Mc) := by linarith only [hL, hjoint]
    have hp : 0 < Mb + 4 * Mc := pos_of_mul_pos_right hsum (by positivity)
    calc
      0 < qb * (Mb + 4 * Mc) := mul_pos hqb hp
      _ = qb * Mb + (4 * qb) * Mc := by ring
      _ ≤ qb * Mb + qc * Mc :=
        add_le_add_right (mul_le_mul_of_nonpos_right hweight (le_of_not_ge hMc)) _

/-- The strict late-contact cross inequality constrains the reference
root far enough from the later lower contact to give the quadratic
ratio threshold. -/
theorem reversed_lateContact_ratio_gt {a y c d : ℝ}
    (hay : a < y) (hyc : y < c) (hcd : c < d)
    (hcross : 2 * (d - y) * (y - a) < (d - c) * (c - a)) :
    3 + 2 * Real.sqrt 2 < (d - y) / (y - a) := by
  let D := d - y
  let Y := y - a
  let v := c - y
  have hY : 0 < Y := sub_pos.mpr hay
  have hD : 0 < D := sub_pos.mpr (hyc.trans hcd)
  have hv : 0 < v := sub_pos.mpr hyc
  have hp : D * Y < v * (D - Y - v) := by
    dsimp only [D, Y, v]
    nlinarith only [hcross]
  have hDiff : 0 < D - Y - v :=
    pos_of_mul_pos_right ((mul_pos hD hY).trans hp) hv.le
  have hDY : Y < D := by linarith
  have hdisc : 4 * D * Y < (D - Y) ^ 2 := by
    nlinarith only [hp, sq_nonneg (D - Y - 2 * v)]
  let r := D / Y
  have hr : 1 < r := (lt_div_iff₀ hY).mpr (by simpa using hDY)
  have hrel : D = r * Y := (div_mul_cancel₀ D hY.ne').symm
  have hquad : 8 < (r - 3) ^ 2 := by
    rw [hrel] at hdisc
    have hmul : 0 < ((r - 3) ^ 2 - 8) * Y ^ 2 := by
      nlinarith only [hdisc]
    exact sub_pos.mp (pos_of_mul_pos_left hmul (sq_nonneg Y))
  have hr3 : 3 < r := by
    by_contra! hn
    have hn' := mul_nonneg (show 0 ≤ 3 - r by linarith) (show 0 ≤ r - 1 by linarith)
    nlinarith only [hn', hn, hr, hquad]
  have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change 3 + 2 * Real.sqrt 2 < r
  by_contra! hn
  have hh := pow_le_pow_left₀ (show 0 ≤ r - 3 by linarith) (show r - 3 ≤ 2 * Real.sqrt 2 by linarith) 2
  nlinarith only [hh, hs, hquad]

end SPR.N7
