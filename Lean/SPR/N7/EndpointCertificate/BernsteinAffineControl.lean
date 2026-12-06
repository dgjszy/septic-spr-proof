import SPR.N7.EndpointCertificate.BernsteinCube
import Mathlib.Tactic

/-!
# Direct affine Bernstein controls

Each local interval is represented by its left endpoint and
length. Expanding an affine power in one coordinate and
changing its basis gives a small, dense row of controls.
-/

namespace SPR.N7.EndpointCertificate

private theorem affineListRangeSum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- One local interval in a coordinate of a fixed certificate. -/
structure AffineInterval where
  left : ℚ
  length : ℚ

/-- The exact conversion of a single affine power to degree n
unnormalized Bernstein controls on the canonical unit interval. -/
def affinePowerControl (D : AffineInterval) (n d j : ℕ) : ℚ :=
  ((List.range (d + 1)).map fun k ↦ D.left ^ (d - k) * D.length ^ k *
    (monomialControl d 0 k : ℚ) * (monomialControl n k j : ℚ)).sum

/-- The binomial derivation of the dense affine control row. -/
theorem affinePowerControl_eval (D : AffineInterval) {n d : ℕ} (hd : d ≤ n) (x : ℝ) :
    ((D.left : ℝ) + (D.length : ℝ) * x) ^ d =
      ∑ j ∈ Finset.range (n + 1), (affinePowerControl D n d j : ℝ) * weight n j x := by
  have hchoose (k : ℕ) : monomialControl d 0 k = d.choose k := by
    simp [monomialControl, Nat.choose_eq_descFactorial_div_factorial]
  have hcoeff (j : ℕ) : (affinePowerControl D n d j : ℝ) =
      ∑ k ∈ Finset.range (d + 1), (D.left : ℝ) ^ (d - k) * (D.length : ℝ) ^ k *
        (d.choose k : ℝ) * (monomialControl n k j : ℝ) := by
    simp [affinePowerControl, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul,
      affineListRangeSum, hchoose]
  rw [add_comm, add_pow]
  simp_rw [hcoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hd
  calc
    _ = ((D.left : ℝ) ^ (d - k) * (D.length : ℝ) ^ k * (d.choose k : ℝ)) * x ^ k := by
      rw [mul_pow]
      ring
    _ = _ := by
      rw [monomial_eq_control_sum hk' x, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

end SPR.N7.EndpointCertificate
