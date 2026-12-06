import SPR.N7.EndpointCertificate.BernsteinAffineControl
import Mathlib.Data.Rat.Cast.Order

/-!
# Integer powers for exact dyadic Bernstein calculations

A depth-d interval is `[(a / 2^d), ((a + 1) / 2^d)]`.
Multiplying every control by the same positive power of its
denominator reduces all coefficient tests to integer arithmetic.
-/

namespace SPR.N7.EndpointCertificate

/-- The left dyadic grid index and its depth. -/
structure DyadicInterval where
  index : ℕ
  depth : ℕ

/-- Interpret the dyadic interval in the rational affine coordinates. -/
def DyadicInterval.affine (D : DyadicInterval) : AffineInterval :=
  ⟨(D.index : ℚ) / 2 ^ D.depth, 1 / 2 ^ D.depth⟩

/-- The binomial row at the common positive denominator. -/
def dyadicPowerRow (D : DyadicInterval) (n d j : ℕ) : ℕ :=
  2 ^ (D.depth * (n - d)) * (((List.range (d + 1)).map fun k ↦
    D.index ^ (d - k) * monomialControl d 0 k * monomialControl n k j).sum)

/-- The only scale relating the integer row to the affine row
is the whole coordinate's dyadic denominator to degree n. -/
theorem dyadicPowerRow_exact (D : DyadicInterval) {n d : ℕ} (hd : d ≤ n) (j : ℕ) :
    (dyadicPowerRow D n d j : ℚ) =
      (2 : ℚ) ^ (D.depth * n) * affinePowerControl D.affine n d j := by
  have castSum (L : List ℕ) : (L.sum : ℚ) = (L.map fun v : ℕ ↦ (v : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons b L ih => simp [ih]
  unfold dyadicPowerRow affinePowerControl
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, castSum, List.map_map,
    Function.comp_def, DyadicInterval.affine, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  simp only [div_pow, one_pow]
  rw [div_mul_div_comm, mul_one, ← pow_add, Nat.sub_add_cancel hk', ← pow_mul]
  have hPow : (2 : ℚ) ^ (D.depth * n) =
      2 ^ (D.depth * (n - d)) * 2 ^ (D.depth * d) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hd]
  rw [hPow]
  have hd₂ : (2 : ℚ) ^ (D.depth * d) ≠ 0 := by positivity
  field_simp [hd₂]

end SPR.N7.EndpointCertificate
