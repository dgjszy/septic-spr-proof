import SPR.N7.EndpointCertificate.ZeroWidthChartPriceData
import SPR.N7.EndpointCertificate.IntegerPowerReadouts

/-!
# Exact ordinary power expressions for the seven zero-width charts

The affine factors are doubled before multiplication so every coefficient
is integral. Triangular charts use the same product coordinate as the
physical cover. The removed initial power is recovered by a packed identity.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

/-- Twice the two actual local chart coordinates as integral circuits. -/
def zeroWidthDoubledCoordinates (C : ZeroPriceChart) : IntegralPowerCircuit × IntegralPowerCircuit :=
  let X := coordinate .first
  let Y := coordinate .second
  let M := zeroWidthChartMap C
  let uv := match M.triangle with
    | none => (X, Y)
    | some false => (X, X * Y)
    | some true => (X * Y, X)
  (constant M.xOffset + constant M.xSign * uv.1,
    constant M.yOffset + constant M.ySign * uv.2)

/-- The folded linear and triangular maps agree with their physical values. -/
theorem zeroWidthDoubledCoordinates_real (C : ZeroPriceChart) (x y z : ℝ) :
    ((zeroWidthDoubledCoordinates C).1.realValue x y z = 2 * C.first x y) ∧
    ((zeroWidthDoubledCoordinates C).2.realValue x y z = 2 * C.second x y) := by
  cases C <;> constructor <;>
    norm_num [zeroWidthDoubledCoordinates, zeroWidthChartMap, ZeroPriceChart.first,
      ZeroPriceChart.second] <;> ring

/-- A fixed integer power term with both missing powers of two. -/
def zeroWidthPackedChartTerm (C : ZeroPriceChart) (deg : Index) (a : Term) :
    IntegralPowerCircuit :=
  let Z := coordinate .third
  let Q := zeroWidthDoubledCoordinates C
  constant a.coeff.num *
    constant (2 ^ (deg.1 - a.index.1) : ℕ) * Q.1 ^ a.index.1 *
    constant (2 ^ (deg.2.1 - a.index.2.1) : ℕ) * Q.2 ^ a.index.2.1 *
    Z ^ a.index.2.2

/-- The exact scaled chart polynomial without expanding its terms. -/
def zeroWidthPackedChart (C : ZeroPriceChart) (deg : Index) : List Term → IntegralPowerCircuit
  | [] => constant 0
  | a :: p => zeroWidthPackedChartTerm C deg a + zeroWidthPackedChart C deg p

/-- The raw circuit is the physical comparison with an explicit common scale. -/
theorem zeroWidthPackedChart_value (C : ZeroPriceChart) (deg : Index) (p : List Term)
    (hp : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1)
    (hZ : ∀ a ∈ p, a.coeff.den = 1) (x y z : ℝ) :
    (zeroWidthPackedChart C deg p).realValue x y z =
      (2 : ℝ) ^ (deg.1 + deg.2.1) *
        weighted (PowerBasis.power (C.first x y) (C.second x y) z) p := by
  induction p with
  | nil => simp [zeroWidthPackedChart, weighted]
  | cons a p ih =>
    have hdeg := hp a List.mem_cons_self
    have ha : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (hZ a List.mem_cons_self)
    obtain ⟨h₁,h₂⟩ := zeroWidthDoubledCoordinates_real C x y z
    simp only [zeroWidthPackedChart, realValue_add, zeroWidthPackedChartTerm, realValue_mul,
      realValue_constant, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_pow, Nat.cast_ofNat, realValue_pow, realValue_coordinate_third,
      h₁, h₂, ha, weighted_cons]
    rw [ih (fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)) (fun b hb ↦ hZ b (List.mem_cons_of_mem _ hb))]
    have hs (n d : ℕ) (h : d ≤ n) : (2 : ℝ) ^ (n - d) * 2 ^ d = 2 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [pow_add]
    unfold PowerBasis.power
    simp only [mul_pow]
    linear_combination (a.coeff : ℝ) * (C.first x y) ^ a.index.1 *
      (C.second x y) ^ a.index.2.1 * z ^ a.index.2.2 *
        ((2 : ℝ) ^ (deg.2.1 - a.index.2.1) * 2 ^ a.index.2.1) * hs _ _ hdeg.1 +
      (2 : ℝ) ^ deg.1 * (a.coeff : ℝ) * (C.first x y) ^ a.index.1 *
        (C.second x y) ^ a.index.2.1 * z ^ a.index.2.2 * hs _ _ hdeg.2

end SPR.N7.EndpointCertificate
