import SPR.N7.EndpointCertificate.DyadicHomogeneousControlIdentity
import SPR.N7.EndpointCertificate.DyadicFaceSamples

/-!
# A packed sign and an exact face sample close one dyadic leaf

The packed integer mask certifies the original dyadic control signs.
Strict negativity of the same comparison at one exact midpoint detects
a supported strict control on that relative face.
-/

namespace SPR.N7.EndpointCertificate

open Polynomial

/-- One checked packed sign determines every original integer control. -/
theorem dyadicPacked_nonpos (D : DyadicCube) {deg : Index} (p : PowerBasis)
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true) (hZ : integerPowerBasis p = true)
    (hd : deg.1 < 64 ∧ deg.2.1 < 64)
    {bits slots : ℕ} (hb : 1 < 2 ^ bits)
    (hmass : (dyadicHomogeneous D deg p.trim.terms).budget +
      ((2 ^ (bits - 1) - 1 : ℕ) : ℤ) < powerSignBase bits)
    (hcheck : (dyadicHomogeneous D deg p.trim.terms).signCheck bits slots = true) :
    ∀ i ≤ deg.1, ∀ j ≤ deg.2.1, ∀ k ≤ deg.2.2,
      dyadicCubeControl D deg (i, j, k) p.trim.terms ≤ 0 := by
  have htd (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
  have hi (a : Term) (ha : a ∈ p.trim.terms) : a.coeff.den = 1 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hZ) a ha)
  have hn := (dyadicHomogeneous D deg p.trim.terms).coeff_nonnegative hb hmass hcheck
  rw [dyadicEncodedControls_eq D deg p.trim.terms htd hi] at hn
  intro i hi j hj k hk
  have h := hn (powerCode (i, j, k))
  rw [dyadicEncodedControls_coeff hd ⟨hi, hj, hk⟩] at h
  exact neg_nonneg.mp h

/-- Endpoint support is recovered from strict positivity of its weight. -/
theorem FaceCoordinate.allows_of_weight_pos {f : FaceCoordinate} {n j : ℕ}
    {x : ℝ} (hjn : j ≤ n) (hx : f.Matches x) (hw : 0 < weight n j x) : f.Allows n j := by
  cases f with
  | low =>
    change x = 0 at hx
    change j = 0
    by_contra hne
    simpa [hx, hne, weight] using hw
  | interior =>
    exact hjn
  | high =>
    change x = 1 at hx
    change j = n
    by_contra hne
    have hd : n - j ≠ 0 := by omega
    simpa [hx, hd, weight] using hw

private theorem exists_neg_of_sum_lt_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hn : ∑ i ∈ s, f i < 0) : ∃ i ∈ s, f i < 0 := by
  by_contra! h
  exact hn.not_ge (Finset.sum_nonneg h)

/-- The midpoint sign detects a strictly negative original control
supported on the same closed relative face. -/
theorem dyadicSample_supported_neg (D : DyadicCube) {deg : Index} (p : PowerBasis)
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true) (hZ : integerPowerBasis p = true)
    {f : CubeFace} (hs : dyadicSampleValue D deg f p.trim.terms < 0) :
    ∃ i ≤ deg.1, ∃ j ≤ deg.2.1, ∃ k ≤ deg.2.2,
      f.1.Allows deg.1 i ∧ f.2.1.Allows deg.2.1 j ∧ f.2.2.Allows deg.2.2 k ∧
        dyadicCubeControl D deg (i, j, k) p.trim.terms < 0 := by
  let x := f.1.rationalSample
  let y := f.2.1.rationalSample
  let z := f.2.2.rationalSample
  have htd (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
  have hi (a : Term) (ha : a ∈ p.trim.terms) : a.coeff.den = 1 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hZ) a ha)
  have hS := dyadicSampleValue_exact D deg f p.trim.terms htd hi
  have hR : (dyadicSampleValue D deg f p.trim.terms : ℝ) < 0 := by exact_mod_cast hs
  rw [hS] at hR
  have hP : 0 < dyadicSampleScale D deg := by unfold dyadicSampleScale; positivity
  have hN := neg_of_mul_neg_right hR hP.le
  rw [affineCubeControl_eval D.affine _ htd] at hN
  obtain ⟨i, hi', hN⟩ := exists_neg_of_sum_lt_zero hN
  obtain ⟨j, hj, hN⟩ := exists_neg_of_sum_lt_zero hN
  obtain ⟨k, hk, hN⟩ := exists_neg_of_sum_lt_zero hN
  have hi₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
  have hj₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsample (f : FaceCoordinate) : f.rationalSample ∈ Set.Icc (0 : ℝ) 1 := by
    cases f <;> norm_num [FaceCoordinate.rationalSample, FaceCoordinate.sampleNumerator, Set.mem_Icc]
  have hwn (n j : ℕ) (f : FaceCoordinate) : 0 ≤ weight n j f.rationalSample :=
    mul_nonneg (pow_nonneg (hsample f).1 _) (pow_nonneg (sub_nonneg.mpr (hsample f).2) _)
  have hWn : 0 ≤ cubeWeight deg.1 deg.2.1 deg.2.2 x y z (i, j, k) :=
    mul_nonneg (mul_nonneg (hwn _ _ f.1) (hwn _ _ f.2.1)) (hwn _ _ f.2.2)
  have hcontrols : (affineCubeControl D.affine deg (i, j, k) p.trim.terms : ℝ) < 0 :=
    neg_of_mul_neg_left hN hWn
  have hwp : 0 < cubeWeight deg.1 deg.2.1 deg.2.2 x y z (i, j, k) := by
    apply hWn.lt_of_ne
    intro hzero
    rw [← hzero, mul_zero] at hN
    exact (lt_irrefl 0) hN
  have h₁₂ := pos_of_mul_pos_left hwp (hwn _ _ f.2.2)
  have h₁ := pos_of_mul_pos_left h₁₂ (hwn _ _ f.2.1)
  have h₂ := pos_of_mul_pos_right h₁₂ (hwn _ _ f.1)
  have h₃ := pos_of_mul_pos_right hwp (mul_nonneg (hwn _ _ f.1) (hwn _ _ f.2.1))
  have he := dyadicCubeControl_exact D deg (i, j, k) p.trim.terms htd hi
  have hR' : (dyadicCubeControl D deg (i, j, k) p.trim.terms : ℝ) =
      (D.scale deg : ℝ) * (affineCubeControl D.affine deg (i, j, k) p.trim.terms : ℝ) := by
    exact_mod_cast he
  have hneg : (dyadicCubeControl D deg (i, j, k) p.trim.terms : ℝ) < 0 := by
    rw [hR']
    apply mul_neg_of_pos_of_neg _ hcontrols
    unfold DyadicCube.scale
    positivity
  exact ⟨i, hi₀, j, hj₀, k, hk₀,
    FaceCoordinate.allows_of_weight_pos hi₀ f.1.matches_rationalSample h₁,
    FaceCoordinate.allows_of_weight_pos hj₀ f.2.1.matches_rationalSample h₂,
    FaceCoordinate.allows_of_weight_pos hk₀ f.2.2.matches_rationalSample h₃, by exact_mod_cast hneg⟩

end SPR.N7.EndpointCertificate
