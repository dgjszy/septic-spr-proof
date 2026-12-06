import SPR.N7.PhysicalWidthReduction
import SPR.N7.SquareExteriorTransport

/-!
# Assembly of the three actual septic endpoint exclusions

The first-loss classification uses three verified chart interfaces.
This composition retains the original width-minimal independent box
and its same physical rows in the two original endpoint alternatives.
-/

namespace SPR.N7

open Polynomial Set SPR.General

/-- The zero constant width and its actual strict prices. -/
def ZeroConstantSquareExclusion : Prop :=
  ∀ F : SquarePriceFaceChart, F.U.coeff 0 ≠ 0

/-- The exact infinite-exterior configurations produced by transport. -/
def InfiniteSquareLimitExclusion : Prop :=
  ∀ (F : SquarePriceFaceChart) (x : ℝ), x ∈ Ioo F.x 1 →
    let A := F.exteriorPrices
    A.quadraticBudget 0 x = 0 → 0 < A.i₂ x →
    0 ≤ (A.width 0 x).coeff 0 → 0 < (A.width 0 x).coeff 1 →
    (A.width 0 x).coeff 2 = 0 → F.p * x + (1 - x) / F.q < 1 → False

/-- The original zero-end word on the exact width-minimal first-loss box. -/
def OriginLastWordExclusion : Prop :=
  ∀ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)), K.Stable → ¬ K.HasSPR →
    (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) →
    physicalPhaseWordKind (numeratorPoly D.weak) = .origin →
    T.phaseWord B = [1, 2, 2, 3, 4, 5, 5] → False

/-- The original infinity-end word on the exact width-minimal first-loss box. -/
def DirectLastWordExclusion : Prop :=
  ∀ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)), K.Stable → ¬ K.HasSPR →
    (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) →
    physicalPhaseWordKind (numeratorPoly D.weak) = .infinity →
    T.phaseWord B = [1, 1, 2, 3, 4, 4, 5] →
    width K 3 = 0 → (width K 0 = 0 ∨ width K 4 = 0) → False

/-- The last outstanding case of the original infinity-end word.
The constant coefficient width is strictly positive and the ordinary
quadratic even width is zero. -/
def DirectLastPositiveConstantExclusion : Prop :=
  ∀ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)), K.Stable → ¬ K.HasSPR →
    (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) →
    physicalPhaseWordKind (numeratorPoly D.weak) = .infinity →
    T.phaseWord B = [1, 1, 2, 3, 4, 4, 5] →
    width K 3 = 0 → 0 < width K 0 → width K 4 = 0 → False

/-- Explicit composition of the endpoint contradictions with the exact septics statement. -/
theorem robustSPR_of_endpoint_exclusions (hzero : ZeroConstantSquareExclusion)
    (hinfinity : InfiniteSquareLimitExclusion) (horigin : OriginLastWordExclusion)
    (hdirect : DirectLastWordExclusion) : RobustSPRStatement := by
  by_contra hf
  rcases firstLoss_remaining_width_faces hf with
    ⟨Q, x, hx, hwn, hw₃, hface, hprice⟩ | ⟨K, D, T, B, hs, hKf, hmin, hcase⟩
  · obtain ⟨F, he⟩ := Q.squareFaceChart_exists hx.1 hx.2 hwn hw₃ hprice
    rcases hface with hC | hQ
    · exact hzero F ((he 0).mpr hC)
    · obtain ⟨v, hv, hquad, hi₂, hwidth₀, hwidth₁, hwidth₂, hstrict⟩ :=
        F.exterior_limit ((he 2).mpr hQ) hzero
      exact hinfinity F v hv hquad hi₂ hwidth₀ hwidth₁ hwidth₂ hstrict
  · rcases hcase with ⟨hk, hw⟩ | ⟨hk, hw, h₃, he⟩
    · exact horigin K D T B hs hKf hmin hk hw
    · exact hdirect K D T B hs hKf hmin hk hw h₃ he

end SPR.N7
