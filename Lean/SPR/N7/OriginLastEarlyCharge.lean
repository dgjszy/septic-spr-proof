import SPR.N7.ReversedOddWidth

/-!
# Coupling the actual early and late upper-contact prices

The early distance estimate and the ordinary cubic derivative
allowance are both positive at the same two contact points.
The resulting early charge leaves a strict cross-gap condition.
-/

namespace SPR.N7

/-- The two exact lower bounds on the early contact charge
have the same positive denominator and retain the cross term. -/
theorem originLast_early_fraction_compare {A S u : ℝ}
    (hA : 0 < A) (hAS : A < S) (hu : 0 < u) :
    (u + A) / (1 + A) ≤ ((S + 1) * u + 2 * A * S) / (A * S + A + S) := by
  have hS := hA.trans hAS
  apply (div_le_div_iff₀ (add_pos zero_lt_one hA)
    (add_pos (add_pos (mul_pos hA hS) hA) hS)).mpr
  have hmono : 0 < (1 + A) * S - A := by
    nlinarith only [mul_pos hA hS, hAS]
  have hex := mul_pos hA hmono
  nlinarith only [hex, hu]

/-- Scaling the true early derivative allowance to the late contact gives
its exact lower bound from the original early positions and price. -/
theorem originLast_early_charge {A S u e D R M O h : ℝ}
    (hA : 0 < A) (hAS : A < S) (hu : 0 < u)
    (he : 0 < e) (he₁ : e ≤ 1) (hD : 0 < D) (hR : 0 < R)
    (hO : 0 < O) (hh : 0 < h)
    (hroot : S + 1 < O / h)
    (hcurve : R < (1 + 1 / A + 1 / S) / D)
    (hEarly : u / (A * S * h) + 2 * e / O < M) :
    e * D * ((u + A) / (1 + A)) < O * M / R := by
  have hS := hA.trans hAS
  have hAS₀ := mul_pos hA hS
  let N := (S + 1) * u + 2 * A * S
  let Q := A * S + A + S
  have hQ : 0 < Q := add_pos (add_pos hAS₀ hA) hS
  have hN : 0 < N := by unfold N; positivity
  have hscale : O * (u / (A * S * h) + 2 * e / O) <
      O * M := mul_lt_mul_of_pos_left hEarly hO
  have hp : (S + 1) * (u / (A * S)) < O / h * (u / (A * S)) :=
    mul_lt_mul_of_pos_right hroot (div_pos hu hAS₀)
  have hnum : e * N / (A * S) < O * M := by
    have hmon := mul_le_mul_of_nonneg_right he₁ (mul_nonneg
      (add_pos hS zero_lt_one).le (div_nonneg hu.le hAS₀.le))
    have he₀ : O * (u / (A * S * h) + 2 * e / O) = O / h * (u / (A * S)) + 2 * e := by
      field_simp [hA.ne', hS.ne', hO.ne', hh.ne']
    have he₁' : e * N / (A * S) = e * ((S + 1) * (u / (A * S))) + 2 * e := by
      unfold N
      field_simp [hA.ne', hS.ne']
    rw [he₀] at hscale
    rw [he₁']
    linarith only [hscale, hp, hmon]
  have hcoeff : D * R < Q / (A * S) := by
    have h := (lt_div_iff₀ hD).mp hcurve
    have heq : Q / (A * S) = 1 + 1 / A + 1 / S := by
      unfold Q
      field_simp [hA.ne', hS.ne']
      ring
    rwa [heq, mul_comm]
  have hstrict : e * D * (N / Q) * R < O * M := by
    calc
      _ = (e * N / Q) * (D * R) := by ring
      _ < (e * N / Q) * (Q / (A * S)) :=
        mul_lt_mul_of_pos_left hcoeff (div_pos (mul_pos he hN) hQ)
      _ = e * N / (A * S) := by field_simp [hQ.ne', hA.ne', hS.ne']
      _ < _ := hnum
  exact (mul_le_mul_of_nonneg_left (originLast_early_fraction_compare hA hAS hu)
    (mul_pos he hD).le).trans_lt ((lt_div_iff₀ hR).mpr hstrict)

/-- The two actual upper charges bound the physical cross-gap and
force the corresponding strict quadratic distance threshold. -/
theorem originLast_upper_cross_gap {a y c d e early late : ℝ}
    (hay : a < y) (hyc : y < c) (hcd : c < d) (he : 0 < e)
    (hEarly : e * ((d - y) / (d - c)) * ((y - a) / (c - a)) < early)
    (hLate : -(e / 2) < late) (hsum : early + late < 0) :
    2 * (d - y) * (y - a) < (d - c) * (c - a) ∧
      3 + 2 * Real.sqrt 2 < (d - y) / (y - a) := by
  have h := add_lt_add hEarly hLate
  have h' : ((d - y) / (d - c)) * ((y - a) / (c - a)) < 1 / 2 := by
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [h, hsum]
  rw [div_mul_div_comm] at h'
  have heq := (div_lt_iff₀ (mul_pos (sub_pos.mpr hcd)
    (sub_pos.mpr (hay.trans hyc)))).mp h'
  have hcross : 2 * (d - y) * (y - a) < (d - c) * (c - a) := by
    linarith only [heq]
  exact ⟨hcross, reversed_lateContact_ratio_gt hay hyc hcd hcross⟩

end SPR.N7
