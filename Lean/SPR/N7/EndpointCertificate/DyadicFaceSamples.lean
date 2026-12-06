import SPR.N7.EndpointCertificate.BernsteinStrictDyadic

/-!
# Exact midpoint evaluation on a closed relative face

A representative point uses coordinates zero, one half, or one.
The dyadic leaf therefore evaluates each original ordinary term
using only integers and one explicitly positive denominator.
-/

namespace SPR.N7.EndpointCertificate

/-- Twice the representative value of one face coordinate. -/
def FaceCoordinate.sampleNumerator : FaceCoordinate → ℕ
  | .low => 0
  | .interior => 1
  | .high => 2

/-- The representative midpoint of a one-coordinate relative face. -/
noncomputable def FaceCoordinate.rationalSample (f : FaceCoordinate) : ℝ :=
  f.sampleNumerator / 2

/-- The representative point lies in the indicated relative face. -/
theorem FaceCoordinate.matches_rationalSample (f : FaceCoordinate) : f.Matches f.rationalSample := by
  cases f <;> norm_num [FaceCoordinate.rationalSample, FaceCoordinate.sampleNumerator,
    FaceCoordinate.Matches]

/-- The integer numerator in one dyadic coordinate at the relative midpoint. -/
def dyadicSampleAxis (D : DyadicInterval) (f : FaceCoordinate) (n i : ℕ) : ℕ :=
  (2 * D.index + f.sampleNumerator) ^ i * 2 ^ ((D.depth + 1) * (n - i))

/-- One coefficient read with a common per-axis denominator. -/
def dyadicSampleValue (D : DyadicCube) (deg : Index) (f : CubeFace) (p : List Term) : ℤ :=
  (p.map fun a ↦ a.coeff.num *
    (dyadicSampleAxis D.first f.1 deg.1 a.index.1 : ℤ) *
    (dyadicSampleAxis D.second f.2.1 deg.2.1 a.index.2.1 : ℤ) *
    (dyadicSampleAxis D.third f.2.2 deg.2.2 a.index.2.2 : ℤ)).sum

theorem dyadicSampleAxis_exact (D : DyadicInterval) (f : FaceCoordinate) {n i : ℕ} (hi : i ≤ n) :
    (dyadicSampleAxis D f n i : ℝ) =
      (2 : ℝ) ^ ((D.depth + 1) * n) * (D.affine.point f.rationalSample) ^ i := by
  let k := (2 : ℝ) ^ D.depth
  have hk : 0 < k := by unfold k; positivity
  have h : D.affine.point f.rationalSample = (2 * (D.index : ℝ) + f.sampleNumerator) / (2 * k) := by
    simp only [AffineInterval.point, DyadicInterval.affine, FaceCoordinate.rationalSample, k,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
    field_simp [hk.ne']
  simp only [dyadicSampleAxis, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [h, div_pow]
  have hpow : (2 : ℝ) ^ ((D.depth + 1) * n) =
      (2 * k) ^ (n - i) * (2 * k) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi, pow_mul]
    unfold k
    rw [pow_succ, mul_comm]
  have hpow' : (2 : ℝ) ^ ((D.depth + 1) * (n - i)) = (2 * k) ^ (n - i) := by
    rw [pow_mul]
    unfold k
    rw [pow_succ, mul_comm]
  rw [hpow, hpow']
  field_simp [hk.ne']

/-- The common positive factor for the three midpoint numerators. -/
noncomputable def dyadicSampleScale (D : DyadicCube) (deg : Index) : ℝ :=
  2 ^ ((D.first.depth + 1) * deg.1) * 2 ^ ((D.second.depth + 1) * deg.2.1) *
    2 ^ ((D.third.depth + 1) * deg.2.2)

/-- The exact midpoint sign is the sign of the original local polynomial. -/
theorem dyadicSampleValue_exact (D : DyadicCube) (deg : Index) (f : CubeFace) (p : List Term)
    (hp : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (hZ : ∀ a ∈ p, a.coeff.den = 1) :
    (dyadicSampleValue D deg f p : ℝ) = dyadicSampleScale D deg *
      weighted (PowerBasis.power (D.affine.first.point f.1.rationalSample)
        (D.affine.second.point f.2.1.rationalSample)
        (D.affine.third.point f.2.2.rationalSample)) p := by
  induction p with
  | nil => simp [dyadicSampleValue, weighted]
  | cons a p ih =>
    have hdeg := hp a List.mem_cons_self
    have hcoeff : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (hZ a List.mem_cons_self)
    simp only [dyadicSampleValue, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, hcoeff, dyadicSampleAxis_exact D.first f.1 hdeg.1,
      dyadicSampleAxis_exact D.second f.2.1 hdeg.2.1,
      dyadicSampleAxis_exact D.third f.2.2 hdeg.2.2, weighted_cons]
    have he := ih (fun b hb ↦ hp b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hZ b (List.mem_cons_of_mem _ hb))
    simp only [dyadicSampleValue] at he
    rw [he]
    unfold dyadicSampleScale DyadicCube.affine PowerBasis.power
    ring

end SPR.N7.EndpointCertificate
