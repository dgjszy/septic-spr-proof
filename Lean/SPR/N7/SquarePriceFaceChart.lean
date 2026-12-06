import SPR.N7.SquarePriceActualWindow
import SPR.N7.SquarePriceWidthReadout

/-!
# The complete normalized real-square chart

This chart retains the original exact spectrum, all ordinary
width signs, the strict price, the half-distance inequality,
and the true values at each of the three reference poles.
-/

namespace SPR.N7

open Polynomial

/-- The real-square data after the common scaling of the last
reference pole to one, with the exterior contact still finite. -/
structure SquarePriceFaceChart where
  t : ℝ
  e : ℝ
  p : ℝ
  q : ℝ
  x : ℝ
  H : ℝ[X]
  G : ℝ[X]
  I : ℝ[X]
  U : ℝ[X]
  t_pos : 0 < t
  t_lt_one : t < 1
  e_gt_one : 1 < e
  half_distance : 2 * t ≤ e
  p_pos : 0 < p
  p_lt_one : p < 1
  q_pos : 0 < q
  q_lt_one : q < 1
  x_pos : 0 < x
  x_lt_one : x < 1
  p_bound : p < 1 / (1 + q)
  x_bound : x < 1 - q ^ 2
  G_degree : G.natDegree ≤ 2
  I_degree : I.natDegree ≤ 2
  H_degree : H.natDegree ≤ 2
  U_degree : U.natDegree ≤ 3
  I_linear_nonneg : 0 ≤ I.coeff 1
  I_top_pos : 0 < I.coeff 2
  U_nonneg : ∀ j, 0 ≤ U.coeff j
  U_top_pos : 0 < U.coeff 3
  H_eval : ∀ s, H.eval s = ((1 - s) * x / ((1 - t) / t) - s) ^ 2
  G_zero : G.eval 0 = e / p ^ 2
  G_first : G.eval t = (e - t) * q ^ 2
  G_last : G.eval 1 = e - 1
  I_zero : I.eval 0 = t ^ 2 * x ^ 2 * p ^ 4 / (1 - t) ^ 2
  I_first : I.eval t = t ^ 2 * (1 - x) ^ 2 / q ^ 4
  I_last : I.eval 1 = 1
  strict_price : p * x + (1 - x) / q < 1
  spectrum : (Polynomial.C e - X) ^ 2 * H + singlePoleReference t 1 * U = G ^ 2 * I

/-- Any genuine square terminal width face produces the whole
normalized chart and the corresponding original zero coefficient. -/
theorem SinglePoleMotionExit.squareFaceChart_exists (E : SinglePoleMotionExit) {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1)
    (hW : ∀ j, 0 ≤ (E.squareWidth x).coeff j)
    (hW₃ : 0 < (E.squareWidth x).coeff 3)
    (hprice : singlePolePricePass E.u E.l E.m E.v (E.squareLower x)) :
    ∃ F : SquarePriceFaceChart, ∀ j, F.U.coeff j = 0 ↔ (E.squareWidth x).coeff j = 0 := by
  let K := singlePoleContactRatio E.l E.m
  let t := E.u / E.v
  let g := (1 : ℝ) / E.v
  let p := Real.sqrt (K E.v / K 0)
  let q := Real.sqrt (K E.u / K E.v)
  let H := growthRescale E.v 1 (E.squareLower x)
  let G := growthRescale E.v (1 / (E.v * K E.v)) (singlePoleContactPair E.l E.m)
  let I := growthRescale E.v (K E.v ^ 2) (E.squareEarly x)
  let U := growthRescale E.v E.v (E.squareWidth x)
  obtain ⟨ht, ht₁, he, hhalf, hp, hp₁, hq, hq₁, _, hI₁, hI₂, hpB, _, hxB⟩ :=
    E.squarePrice_actual_window hx₀ hx₁ hW hW₃ hprice
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hv := hu.trans huv
  have hK : 0 < K E.v := E.pole_ratios_pos 2
  obtain ⟨hH, hI, hU, hs⟩ := E.square_spectrum x
  obtain ⟨hG, hG₀, hGt, hGv⟩ := E.squarePrice_normalized_contacts
  obtain ⟨hI₀, hIt, hIv⟩ := E.squarePrice_normalized_readings hx₀ hx₁
  have hnormal := squarePrice_scale_spectrum hv hK hs
  have hnew (j : ℕ) := squarePrice_scale_coefficients hv hv (E.squareWidth x) j
  have hform (s : ℝ) : H.eval s =
      ((1 - s) * x / ((1 - t) / t) - s) ^ 2 := by
    rw [show H.eval s = _ from growthRescale_eval _ _ _ _, one_mul, E.squareLower_eval]
    let r := singlePoleSquareRoot E.u E.v x
    obtain ⟨hr, hru, hread, _⟩ := singlePoleSquareRoot_amplitudes hu huv hx₀ hx₁
    have hrr : 0 < E.v - r := sub_pos.mpr (hru.trans huv)
    have ha : r / (E.v - r) = x / ((1 - t) / t) := by
      change r / (E.v - r) = _
      rw [hread]
      unfold t
      field_simp [hv.ne', hu.ne', (sub_pos.mpr huv).ne'] <;> ring
    have hy : (E.v * s - r) / (E.v - r) = s - (1 - s) * (r / (E.v - r)) := by
      field_simp [hrr.ne']
      ring
    change ((E.v * s - r) / (E.v - r)) ^ 2 = _
    rw [hy, ha]
    ring
  have hG0 : G.eval 0 = g / p ^ 2 := by
    change G.eval 0 = g * (p ^ 2)⁻¹ at hG₀
    rw [hG₀, div_eq_mul_inv]
  let F : SquarePriceFaceChart := {
    t := t
    e := g
    p := p
    q := q
    x := x
    H := H
    G := G
    I := I
    U := U
    t_pos := ht
    t_lt_one := ht₁
    e_gt_one := he
    half_distance := hhalf
    p_pos := hp
    p_lt_one := hp₁
    q_pos := hq
    q_lt_one := hq₁
    x_pos := hx₀
    x_lt_one := hx₁
    p_bound := hpB
    x_bound := hxB
    G_degree := hG
    I_degree := (growthRescale_degree_le _ _ _).trans hI
    H_degree := (growthRescale_degree_le _ _ _).trans hH
    U_degree := (growthRescale_degree_le _ _ _).trans hU
    I_linear_nonneg := hI₁
    I_top_pos := hI₂
    U_nonneg := fun j ↦ (hnew j).1.mpr (hW j)
    U_top_pos := (hnew 3).2.1.mpr hW₃
    H_eval := hform
    G_zero := hG0
    G_first := hGt
    G_last := hGv
    I_zero := hI₀
    I_first := hIt
    I_last := hIv
    strict_price := E.squarePrice_normalized_price hx₀ hx₁ hprice
    spectrum := hnormal
  }
  exact ⟨F, fun j ↦ (hnew j).2.2⟩

end SPR.N7
