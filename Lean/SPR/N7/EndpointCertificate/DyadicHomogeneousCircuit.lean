import SPR.N7.EndpointCertificate.IntegerPowerSign

/-!
# Homogeneous integer circuit for one actual dyadic leaf

Passing a local coordinate through the projective map
`x ↦ x / (1 + x)` turns the affine numerator into a linear
integer expression. Raising by the same whole coordinate
degree produces the existing dyadic control polynomial.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

/-- The homogenized image of one coordinate power in a dyadic leaf. -/
def dyadicHomogeneousAxis (D : DyadicInterval) (n i : ℕ)
    (X : IntegralPowerCircuit) : IntegralPowerCircuit :=
  (constant D.index + constant (D.index + 1 : ℕ) * X) ^ i *
    (constant (2 ^ D.depth : ℕ) * (constant 1 + X)) ^ (n - i)

/-- The negative integer comparison after homogeneous substitution. -/
def dyadicHomogeneous (D : DyadicCube) (deg : Index) : List Term → IntegralPowerCircuit
  | [] => constant 0
  | a :: p =>
    constant (-a.coeff.num) *
      dyadicHomogeneousAxis D.first deg.1 a.index.1 (coordinate .first) *
      dyadicHomogeneousAxis D.second deg.2.1 a.index.2.1 (coordinate .second) *
      dyadicHomogeneousAxis D.third deg.2.2 a.index.2.2 (coordinate .third) +
        dyadicHomogeneous D deg p

/-- The real value of the homogeneous axis numerator. -/
theorem dyadicHomogeneousAxis_real (D : DyadicInterval) (n i : ℕ) (X : IntegralPowerCircuit)
    (x y z : ℝ) :
    (dyadicHomogeneousAxis D n i X).realValue x y z =
      ((D.index : ℝ) + (D.index + 1 : ℕ) * X.realValue x y z) ^ i *
        ((2 : ℝ) ^ D.depth * (1 + X.realValue x y z)) ^ (n - i) := by
  simp only [dyadicHomogeneousAxis, realValue_mul, realValue_add, realValue_constant, realValue_pow,
    Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_one, Int.cast_pow, Int.cast_ofNat]

/-- Every original coordinate uses exactly the same common clearing factor. -/
theorem dyadicHomogeneousAxis_factor (D : DyadicInterval) {n i : ℕ} (hi : i ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    ((D.index : ℝ) + (D.index + 1 : ℕ) * t) ^ i *
      ((2 : ℝ) ^ D.depth * (1 + t)) ^ (n - i) =
    ((2 : ℝ) ^ D.depth * (1 + t)) ^ n * (D.affine.point (t / (1 + t))) ^ i := by
  let B := (2 : ℝ) ^ D.depth * (1 + t)
  have ht₀ : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
  have h₂ : 0 < (2 : ℝ) ^ D.depth := by positivity
  have hB : 0 < B := mul_pos h₂ ht₀
  have hmul : B * D.affine.point (t / (1 + t)) =
      (D.index : ℝ) + (D.index + 1 : ℕ) * t := by
    simp only [B, AffineInterval.point, DyadicInterval.affine, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
    field_simp [ht₀.ne', h₂.ne']
    push_cast
    ring
  change _ ^ i * B ^ (n - i) = B ^ n * _
  rw [← hmul, mul_pow]
  calc
    _ = (B ^ (n - i) * B ^ i) * (D.affine.point (t / (1 + t))) ^ i := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi]

/-- Positive normalization of the power basis at the actual dyadic leaf. -/
noncomputable def dyadicProjectiveScale (D : DyadicCube) (deg : Index) (x y z : ℝ) : ℝ :=
  ((2 : ℝ) ^ D.first.depth * (1 + x)) ^ deg.1 *
    ((2 : ℝ) ^ D.second.depth * (1 + y)) ^ deg.2.1 *
    ((2 : ℝ) ^ D.third.depth * (1 + z)) ^ deg.2.2

/-- The compact circuit gives the exact cleared local polynomial. -/
theorem dyadicHomogeneous_realValue (D : DyadicCube) (deg : Index) (p : List Term)
    (hp : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (hZ : ∀ a ∈ p, a.coeff.den = 1) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (dyadicHomogeneous D deg p).realValue x y z =
      -dyadicProjectiveScale D deg x y z *
        weighted (PowerBasis.power (D.affine.first.point (x / (1 + x)))
          (D.affine.second.point (y / (1 + y))) (D.affine.third.point (z / (1 + z)))) p := by
  induction p with
  | nil => simp [dyadicHomogeneous, weighted, realValue_constant]
  | cons a p ih =>
    have hdeg := hp a List.mem_cons_self
    have hden : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (hZ a List.mem_cons_self)
    simp only [dyadicHomogeneous, realValue_add, realValue_mul,
      realValue_constant, Int.cast_neg, hden, dyadicHomogeneousAxis_real,
      realValue_coordinate_first, realValue_coordinate_second, realValue_coordinate_third,
      dyadicHomogeneousAxis_factor D.first hdeg.1 hx,
      dyadicHomogeneousAxis_factor D.second hdeg.2.1 hy,
      dyadicHomogeneousAxis_factor D.third hdeg.2.2 hz, weighted_cons]
    rw [show (dyadicHomogeneous D deg p).realValue x y z = _ from
      ih (fun b hb ↦ hp b (List.mem_cons_of_mem _ hb)) (fun b hb ↦ hZ b (List.mem_cons_of_mem _ hb))]
    unfold dyadicProjectiveScale DyadicCube.affine PowerBasis.power
    ring

end SPR.N7.EndpointCertificate
