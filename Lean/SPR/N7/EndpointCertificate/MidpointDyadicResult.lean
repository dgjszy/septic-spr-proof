import SPR.N7.EndpointCertificate.MidpointDyadicBatch1
import SPR.N7.EndpointCertificate.MidpointDyadicBatch2
import SPR.N7.EndpointCertificate.MidpointDyadicBatch3

/-!
# The exact midpoint sign certificate

The completed cover uses all eighteen checked integer leaves
with the same fixed tensor degree and all three physical signs.
-/

namespace SPR.N7.EndpointCertificate

/-- Every leaf of the fixed partition has a nonpositive comparison. -/
theorem midpointDyadic_checked :
    midpointCertificateTree.DyadicChecked midpointDegrees midpointIntegerComparisons
      DyadicCube.unit :=
  ⟨checkDyadicCube_sound midpointDyadic_firstLeaf,
    ⟨⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf2,
    ⟨checkCachedDyadicCube_sound (midpointInteger_degree 3) midpointDyadic_leaf3,
    ⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf4,
    ⟨checkCachedDyadicCube_sound (midpointInteger_degree 3) midpointDyadic_leaf5,
    ⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf6,
    ⟨⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf7,
    checkCachedDyadicCube_sound (midpointInteger_degree 4) midpointDyadic_leaf8⟩,
    ⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf9,
    checkCachedDyadicCube_sound (midpointInteger_degree 4) midpointDyadic_leaf10⟩⟩⟩⟩⟩⟩⟩,
    ⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf11,
    ⟨⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf12,
    ⟨⟨checkCachedDyadicCube_sound (midpointInteger_degree 1) midpointDyadic_leaf13,
    ⟨⟨checkCachedDyadicCube_sound (midpointInteger_degree 3) midpointDyadic_leaf14,
    checkCachedDyadicCube_sound (midpointInteger_degree 0) midpointDyadic_leaf15⟩,
    checkCachedDyadicCube_sound (midpointInteger_degree 3) midpointDyadic_leaf16⟩⟩,
    checkCachedDyadicCube_sound (midpointInteger_degree 3) midpointDyadic_leaf17⟩⟩,
    checkCachedDyadicCube_sound (midpointInteger_degree 3) midpointDyadic_leaf18⟩⟩⟩⟩

/-- At each point of the closed square, one of the five original
midpoint comparisons is nonpositive. -/
theorem midpointComparisons_nonpos_at_cube {p : CubePoint} (hp : InCube p) :
    ∃ i, (midpointComparisons i).eval p.1 p.2.1 p.2.2 ≤ 0 := by
  have h := CubeTree.affine_checked_of_dyadic midpointDyadic_checked midpointInteger_degree
    midpointInteger_integral
  rw [DyadicCube.unit_affine] at h
  obtain ⟨i, hi⟩ := CubeTree.affine_sound h midpointInteger_degree hp
  change (midpointIntegerComparisons i).eval
    (AffineCube.unit.point p).1 (AffineCube.unit.point p).2.1 (AffineCube.unit.point p).2.2 ≤ 0 at hi
  rw [AffineCube.unit_point, midpointIntegerComparisons_eval] at hi
  exact ⟨i, nonpos_of_mul_nonpos_right hi (by norm_num)⟩

end SPR.N7.EndpointCertificate
