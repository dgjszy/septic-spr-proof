import SPR.N7.EndpointCertificate.ZeroEnd
import SPR.N7.EndpointCertificate.IntegerPowerReadouts
import SPR.N7.EndpointCertificate.ZeroEndRawPriceData
import SPR.N7.EndpointCertificate.ZeroEndCubePriceData

/-!
# Exact ordinary coefficients for the final zero-end price

Two packed integer identities verify the actual price expression
and the subsequent closed-cube substitution. The denominators are
fixed positive integers throughout the cube.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

private def zeroEndRawCircuit : IntegralPowerCircuit :=
  (zeroEndPolynomials (fun q : ℚ ↦ constant q.num)
    (coordinate .first) (coordinate .second) (coordinate .third)).2

private def zeroEndRawData : IntegralPowerCircuit := ofPowerBasis zeroEndRawPricePower

private def zeroEndCubeCNum : IntegralPowerCircuit :=
  let U := coordinate .first
  let V := coordinate .second
  constant 9 * U + constant 5 * V - constant 5 * U * V

private def zeroEndCubeKNum : IntegralPowerCircuit := constant 5 * coordinate .second
private def zeroEndCubeLNum : IntegralPowerCircuit := constant 5 * coordinate .third

private def zeroEndPackedTerm (a : Term) : IntegralPowerCircuit :=
  constant a.coeff.num *
    (constant 12 ^ (11 - a.index.1) * zeroEndCubeCNum ^ a.index.1) *
    (constant 6 ^ (18 - a.index.2.1) * zeroEndCubeKNum ^ a.index.2.1) *
    (constant 7 ^ (8 - a.index.2.2) * zeroEndCubeLNum ^ a.index.2.2)

private def zeroEndPackedSubstitution : List Term → IntegralPowerCircuit
  | [] => constant 0
  | a :: p => zeroEndPackedTerm a + zeroEndPackedSubstitution p

private def zeroEndCubeCircuit : IntegralPowerCircuit :=
  zeroEndPackedSubstitution zeroEndRawPricePower.terms

private def zeroEndCubeData : IntegralPowerCircuit := ofPowerBasis zeroEndCubePricePower

private def zeroEndPackedBase : ℤ := 2 ^ 128

private def zeroEndCubePackedBase : ℤ := 2 ^ 256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The identities use the two compact original circuits and all their fixed coefficients.
private theorem zeroEndPacked_raw (c k ℓ : ℝ) :
    zeroEndRawPricePower.eval c k ℓ =
      (zeroEndPolynomials (fun q : ℚ ↦ (q : ℝ)) c k ℓ).2 := by
  have H := test_eq_of_base (p := zeroEndRawCircuit) (q := zeroEndRawData)
    (B := zeroEndPackedBase) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c k ℓ
  have hZ : ∀ a ∈ zeroEndRawPricePower.terms, a.coeff.den = 1 := by decide +kernel
  change zeroEndRawCircuit.realValue c k ℓ = zeroEndRawData.realValue c k ℓ at H
  rw [zeroEndRawData, realValue_ofPowerBasis _ hZ] at H
  rw [← H]
  simp [zeroEndRawCircuit, zeroEndPolynomials]

/-- The exact integer multiplier used by the closed cube substitution. -/
def zeroEndCubePriceScale : ℕ := 12 ^ 11 * 6 ^ 18 * 7 ^ 8

private theorem zeroEndPackedSubstitution_eval (p : List Term)
    (hZ : ∀ a ∈ p, a.coeff.den = 1)
    (hdeg : ∀ a ∈ p, a.index.1 ≤ 11 ∧ a.index.2.1 ≤ 18 ∧ a.index.2.2 ≤ 8)
    (u v w : ℝ) :
    let k := 5 / 6 * v
    let c := k / 2 + (3 / 4 - k / 2) * u
    let ℓ := 5 / 7 * w
    (zeroEndPackedSubstitution p).realValue u v w =
      (zeroEndCubePriceScale : ℝ) * weighted (PowerBasis.power c k ℓ) p := by
  let k := (5 / 6 : ℝ) * v
  let c := k / 2 + (3 / 4 - k / 2) * u
  let ℓ := (5 / 7 : ℝ) * w
  have hC : zeroEndCubeCNum.realValue u v w = 12 * c := by
    simp [zeroEndCubeCNum, c, k]
    ring
  have hK : zeroEndCubeKNum.realValue u v w = 6 * k := by
    simp [zeroEndCubeKNum, k]
    ring
  have hL : zeroEndCubeLNum.realValue u v w = 7 * ℓ := by
    simp [zeroEndCubeLNum, ℓ]
    ring
  dsimp only
  change _ = _ * weighted (PowerBasis.power c k ℓ) p
  induction p with
  | nil => simp [zeroEndPackedSubstitution, weighted]
  | cons a p ih =>
    have ha : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (hZ a List.mem_cons_self)
    obtain ⟨hc, hk, hℓ⟩ := hdeg a List.mem_cons_self
    have hf (b x : ℝ) (n i : ℕ) (h : i ≤ n) :
        b ^ (n - i) * (b * x) ^ i = b ^ n * x ^ i := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    simp only [zeroEndPackedSubstitution, zeroEndPackedTerm, realValue_add, realValue_mul,
      realValue_constant, realValue_pow, Int.cast_ofNat, ha, hC, hK, hL,
      hf 12 c 11 _ hc, hf 6 k 18 _ hk, hf 7 ℓ 8 _ hℓ, weighted_cons]
    rw [ih (fun b hb ↦ hZ b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hdeg b (List.mem_cons_of_mem _ hb))]
    simp only [PowerBasis.power, zeroEndCubePriceScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The raw power data and the fixed integer cube data certify the exact substitution.
/-- The integer cube polynomial is precisely the original final price
times the positive common scale. -/
theorem zeroEndCubePrice_eval (u v w : ℝ) :
    zeroEndCubePricePower.eval u v w = (zeroEndCubePriceScale : ℝ) *
      (zeroEndCubePolynomials (fun q : ℚ ↦ (q : ℝ)) u v w).2 := by
  have H := test_eq_of_base (p := zeroEndCubeCircuit) (q := zeroEndCubeData)
    (B := zeroEndCubePackedBase) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u v w
  have hZ : ∀ a ∈ zeroEndRawPricePower.terms, a.coeff.den = 1 := by decide +kernel
  have hdeg : ∀ a ∈ zeroEndRawPricePower.terms,
    a.index.1 ≤ 11 ∧ a.index.2.1 ≤ 18 ∧ a.index.2.2 ≤ 8 := by decide +kernel
  have hP : ∀ a ∈ zeroEndCubePricePower.terms, a.coeff.den = 1 := by decide +kernel
  change zeroEndCubeCircuit.realValue u v w = zeroEndCubeData.realValue u v w at H
  rw [zeroEndCubeData, realValue_ofPowerBasis _ hP, zeroEndCubeCircuit,
    zeroEndPackedSubstitution_eval _ hZ hdeg] at H
  change (zeroEndCubePriceScale : ℝ) * zeroEndRawPricePower.eval _ _ _ = _ at H
  rw [zeroEndPacked_raw] at H
  simpa only [zeroEndCubePolynomials, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
    show ∀ k : ℝ, (1 / 2) * k = k / 2 from fun k ↦ by ring] using H.symm

end SPR.N7.EndpointCertificate
