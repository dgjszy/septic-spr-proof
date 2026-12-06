import SPR.N7.EndpointCertificate.DyadicHomogeneousCircuit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Exact identification of the encoded controls

The preexisting affine Bernstein identity and the homogeneous
circuit evaluate to the same polynomial at every positive integer
base. The exponent code separates the finite tensor indices.
-/

namespace SPR.N7.EndpointCertificate

open Polynomial IntegralPowerCircuit

/-- The original integer net as one univariate encoded polynomial. -/
noncomputable def dyadicEncodedControls (D : DyadicCube) (deg : Index) (p : List Term) : ℤ[X] :=
  ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.2.1 + 1),
    ∑ k ∈ Finset.range (deg.2.2 + 1),
      monomial (powerCode (i, j, k)) (-dyadicCubeControl D deg (i, j, k) p)

/-- The raw multiplier converts the ordinary cube weight to a power. -/
theorem dyadicProjective_cubeWeight (D : DyadicCube) {deg i : Index}
    (hi : i.1 ≤ deg.1 ∧ i.2.1 ≤ deg.2.1 ∧ i.2.2 ≤ deg.2.2)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    dyadicProjectiveScale D deg x y z *
      cubeWeight deg.1 deg.2.1 deg.2.2 (x / (1 + x)) (y / (1 + y)) (z / (1 + z)) i =
      (D.scale deg : ℝ) * PowerBasis.power x y z i := by
  have h (n i : ℕ) (hni : i ≤ n) (t : ℝ) (ht : 0 ≤ t) :
      (1 + t) ^ n * weight n i (t / (1 + t)) = t ^ i := by
    have hpos : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
    have he : 1 - t / (1 + t) = 1 / (1 + t) := by
      field_simp [hpos.ne']
      ring
    rw [weight, he, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add]
    have hsum : i + (n - i) = n := by omega
    rw [hsum, mul_div_cancel₀ _ (pow_ne_zero _ hpos.ne')]
  simp only [dyadicProjectiveScale, mul_pow, DyadicCube.scale, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, pow_mul, cubeWeight, PowerBasis.power]
  calc
    _ = ((2 : ℝ) ^ D.first.depth) ^ deg.1 * ((2 : ℝ) ^ D.second.depth) ^ deg.2.1 *
        ((2 : ℝ) ^ D.third.depth) ^ deg.2.2 *
        (((1 + x) ^ deg.1 * weight deg.1 i.1 (x / (1 + x))) *
          ((1 + y) ^ deg.2.1 * weight deg.2.1 i.2.1 (y / (1 + y))) *
          ((1 + z) ^ deg.2.2 * weight deg.2.2 i.2.2 (z / (1 + z)))) := by ring
    _ = _ := by rw [h _ _ hi.1 _ hx, h _ _ hi.2.1 _ hy, h _ _ hi.2.2 _ hz]

/-- The homogeneous circuit evaluates the original tensor of integer controls. -/
theorem dyadicHomogeneous_tensor (D : DyadicCube) (deg : Index) (p : List Term)
    (hp : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (hZ : ∀ a ∈ p, a.coeff.den = 1) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (dyadicHomogeneous D deg p).realValue x y z =
      ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.2.1 + 1),
        ∑ k ∈ Finset.range (deg.2.2 + 1),
          (-(dyadicCubeControl D deg (i, j, k) p : ℝ)) * PowerBasis.power x y z (i, j, k) := by
  rw [dyadicHomogeneous_realValue D deg p hp hZ hx hy hz, affineCubeControl_eval D.affine p hp]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hd : i ≤ deg.1 ∧ j ≤ deg.2.1 ∧ k ≤ deg.2.2 :=
    ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), Nat.lt_succ_iff.mp (Finset.mem_range.mp hj),
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
  have hW := dyadicProjective_cubeWeight D (i := (i, j, k)) hd hx hy hz
  have hC := dyadicCubeControl_exact D deg (i, j, k) p hp hZ
  have hC' : (dyadicCubeControl D deg (i, j, k) p : ℝ) =
      (D.scale deg : ℝ) * (affineCubeControl D.affine deg (i, j, k) p : ℝ) := by exact_mod_cast hC
  rw [hC']
  linear_combination -(affineCubeControl D.affine deg (i, j, k) p : ℝ) * hW

/-- A nonnegative choice of the integral base evaluates the same interpolant. -/
theorem dyadicEncodedControls_eq (D : DyadicCube) (deg : Index) (p : List Term)
    (hp : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (hZ : ∀ a ∈ p, a.coeff.den = 1) :
    encodePowerTerms (dyadicHomogeneous D deg p).terms = dyadicEncodedControls D deg p := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℤ)).mono
  intro B hB
  have hB' : 0 ≤ (B : ℝ) := by exact_mod_cast (show 0 ≤ B from hB)
  change (encodePowerTerms (dyadicHomogeneous D deg p).terms).eval B =
    (dyadicEncodedControls D deg p).eval B
  apply Int.cast_injective (α := ℝ)
  rw [encodePowerTerms_eval]
  have he (t : List IntegralPowerTerm) :
      (↑(integralTermSum (R := ℤ) B (B ^ 64) (B ^ 4096) t) : ℝ) =
      integralTermSum (B : ℝ) ((B : ℝ) ^ 64) ((B : ℝ) ^ 4096) t := by
    induction t with
    | nil => simp [integralTermSum]
    | cons a p ih =>
      simp only [integralTermSum, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
        Int.cast_pow, Int.cast_id] at ih ⊢
      rw [ih]
  rw [he, ← test_eq_termSum]
  change (dyadicHomogeneous D deg p).realValue (B : ℝ) ((B : ℝ) ^ 64) ((B : ℝ) ^ 4096) = _
  rw [dyadicHomogeneous_tensor D deg p hp hZ hB' (pow_nonneg hB' _) (pow_nonneg hB' _)]
  simp only [dyadicEncodedControls, eval_finsetSum, eval_monomial, Int.cast_sum, Int.cast_mul,
    Int.cast_neg, Int.cast_pow]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [PowerBasis.power, powerCode, pow_add, pow_mul, Prod.fst, Prod.snd]

/-- The single masked coefficient is the exact normalized integer Bernstein
control at this tensor index, including points on the boundary. -/
theorem dyadicEncodedControls_coeff {D : DyadicCube} {deg I : Index} {p : List Term}
    (hdeg : deg.1 < 64 ∧ deg.2.1 < 64)
    (hI : I.1 ≤ deg.1 ∧ I.2.1 ≤ deg.2.1 ∧ I.2.2 ≤ deg.2.2) :
    (dyadicEncodedControls D deg p).coeff (powerCode I) = -dyadicCubeControl D deg I p := by
  obtain ⟨a,b,c⟩ := I
  have hA : a < 64 := hI.1.trans_lt hdeg.1
  have hB : b < 64 := hI.2.1.trans_lt hdeg.2
  have hE (i j k : ℕ) (hi : i ≤ deg.1) (hj : j ≤ deg.2.1) :
      powerCode (i, j, k) = powerCode (a, b, c) ↔ i = a ∧ j = b ∧ k = c := by
    constructor
    · intro he
      have h := congrArg powerDecode he
      rw [powerDecode_code (hi.trans_lt hdeg.1) (hj.trans_lt hdeg.2),
        powerDecode_code hA hB] at h
      simpa only [Prod.mk.injEq] using h
    · rintro ⟨rfl,rfl,rfl⟩
      rfl
  simp only [dyadicEncodedControls, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_of_le hI.1))]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr (Nat.lt_succ_of_le hI.2.1))]
    · rw [Finset.sum_eq_single_of_mem c (Finset.mem_range.mpr (Nat.lt_succ_of_le hI.2.2))]
      · simp
      · intro k hk hne
        rw [if_neg (fun he ↦ hne ((hE a b k hI.1 hI.2.1).mp he).2.2)]
    · intro j hj hne
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg (fun he ↦ hne ((hE a j k hI.1
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mp he).2.1)]
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg (fun he ↦ hne ((hE i j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mp he).1)]

end SPR.N7.EndpointCertificate
