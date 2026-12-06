import SPR.N7.InfiniteSquareCubeReadout
import SPR.N7.EndpointCertificate.InfinitePackedPrimitive

/-!
# Primitive price signs from the same infinite physical endpoint

The eight exact integer identities discard only positive factors.
The possible equality in the actual constant width remains the only
non-strict comparison on the open cube.
-/

namespace SPR.N7.EndpointCertificate

open Set

/-- The actual infinite prices imply the eight primitive signs at a
single point in the physical open cube. -/
theorem infiniteSquare_primitive_signs (F : InfiniteSquareActualPrices) :
    ∃ k ∈ Ioo (0 : ℝ) 1, ∃ h ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1,
      ∀ i : Fin 8,
        if i = 4 then 0 ≤ (infinitePrimitive i).eval k h y
        else 0 < (infinitePrimitive i).eval k h y := by
  obtain ⟨k,hk,h,hh,y,hy,hs⟩ := F.cube_signs
  refine ⟨k,hk,h,hh,y,hy,?_⟩
  intro i
  have hprice := hs i
  have hfactor := infinitePrimitiveFactor_pos hk hh hy i
  rw [infinitePacked_eval i k h y] at hprice
  split_ifs at hprice ⊢
  · exact nonneg_of_mul_nonneg_right hprice hfactor
  · exact pos_of_mul_pos_right hprice hfactor.le

end SPR.N7.EndpointCertificate
