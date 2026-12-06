import SPR.N7.EndpointCertificate.InfinitePackedLeafProof
import SPR.N7.EndpointCertificate.InfiniteSquarePrimitiveReadout
import SPR.N7.EndpointAssembly

/-!
# Covering the physical infinite-exterior price domain

The maximal coordinate chart retains the same reflected open cube
and all ties in the maximum. The dyadic leaf cover preserves the
chosen chart point exactly.
-/

namespace SPR.N7.EndpointCertificate

open Set

/-- The exact price and sign checks on a maximum chart. -/
def InfinitePackedChartChecked (c : Fin 3) : Prop :=
  ∃ p : Fin 8 → PowerBasis, (∀ i, InfiniteChartRepresented c i (p i)) ∧
    (infiniteChartTree c).OnLeaves (InfinitePackedLeafProof (infiniteChartDegree c) p) DyadicCube.unit

/-- The three chart checks exclude every actual infinite-exterior
price configuration, including the non-strict constant width. -/
theorem infiniteSquare_impossible_of_chart_checks
    (H : ∀ c, InfinitePackedChartChecked c) (F : InfiniteSquareActualPrices) : False := by
  obtain ⟨k, hk, h, hh, y, hy, hsign⟩ := infiniteSquare_primitive_signs F
  have hk' : 1 - k ∈ Ioo 0 1 := ⟨sub_pos.mpr hk.2, by linarith only [hk.1]⟩
  obtain ⟨c, r, hr, s, hs, t, ht, he⟩ := infiniteChart_cover hk' hh hy
  obtain ⟨p, hrep, hchecks⟩ := H c
  have hsign' (i : Fin 8) : if i = 4 then 0 ≤ (p i).eval r s t else 0 < (p i).eval r s t := by
    have hval := hrep i r s t
    dsimp only at hval
    rw [he] at hval
    simp only [sub_sub_cancel] at hval
    have hp := pow_pos hr.1 (infiniteChartRadialPower i)
    have hi := hsign i
    rw [← hval] at hi
    split_ifs at hi ⊢
    · exact nonneg_of_mul_nonneg_right hi hp
    · exact pos_of_mul_pos_right hi hp.le
  let u : CubePoint := (r, s, t)
  have hu : InCube u := by
    intro a
    cases a
    · exact ⟨hr.1.le, hr.2.le⟩
    · exact ⟨hs.1.le, hs.2⟩
    · exact ⟨ht.1.le, ht.2⟩
  obtain ⟨w, D, q, hD, hc, hq, heq⟩ :=
    CubeTree.exists_leaf_preimage hchecks DyadicCube.valid_unit hu
  rw [DyadicCube.unit_affine, AffineCube.unit_point] at heq
  apply hc.impossible hD hq heq hr hs ht
  · intro i
    have hi := hsign' i
    split_ifs at hi
    · exact hi
    · exact hi.le
  · intro i hi
    simpa only [if_neg hi] using hsign' i

/-- The packed chart proof gives the exact endpoint obligation
used in the unrestricted septic synthesis assembly. -/
theorem infiniteSquare_limit_exclusion_of_chart_checks
    (H : ∀ c, InfinitePackedChartChecked c) : InfiniteSquareLimitExclusion := by
  intro F x hx A hquad hi₂ hw₀ hw₁ hw₂ hstrict
  obtain ⟨P⟩ := F.infinite_prices hx hquad hi₂ hw₀ hw₁ hw₂ hstrict
  exact infiniteSquare_impossible_of_chart_checks H P

end SPR.N7.EndpointCertificate
