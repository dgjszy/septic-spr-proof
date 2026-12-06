import SPR.N7.EndpointCertificate.CubePartition
import SPR.N7.PositiveCubeCharts

/-!
# The fixed dyadic comparisons on the seven zero-width charts

The two tests pair the cleared determinant with the affine
constant and with the negative half-distance budget. Each
leaf records the two integer weights after a common positive
rescaling. All sign and coverage checks are separate proofs.
-/

namespace SPR.N7.EndpointCertificate

/-- The second scalar comparison forced by zero constant width. -/
inductive ZeroWidthPair
  | affineConstant | halfDistance
  deriving DecidableEq

/-- The two nonnegative integer multipliers of one simultaneous test. -/
structure ZeroWidthWeights where
  determinant : ℕ
  other : ℕ

/-- The actual tensor degree used throughout each chart. -/
def zeroWidthChartDegree : ZeroPriceChart → Index
  | .lowerLeftFirst => (46, 24, 4)
  | .lowerLeftSecond => (46, 34, 4)
  | .upperLeft => (34, 24, 4)
  | .lowerRightFirst => (57, 24, 4)
  | .lowerRightSecond => (57, 34, 4)
  | .upperRightFirst => (57, 24, 4)
  | .upperRightSecond => (57, 34, 4)

/-- The exact binary partitions and their integer comparison weights. -/
def zeroWidthChartTree : ZeroWidthPair → ZeroPriceChart → CubeTree ZeroWidthWeights
  | .affineConstant, .lowerLeftFirst =>
    .branch .second (.leaf ⟨511573, 4324604⟩) (.leaf ⟨0, 1⟩)
  | .affineConstant, .lowerLeftSecond =>
    .leaf ⟨0, 1⟩
  | .affineConstant, .upperLeft =>
    .leaf ⟨0, 1⟩
  | .affineConstant, .lowerRightFirst =>
    .branch .first
      (.leaf ⟨981691, 214973696⟩)
      (.branch .second (.leaf ⟨0, 1⟩) (.leaf ⟨1, 0⟩))
  | .affineConstant, .lowerRightSecond =>
    .leaf ⟨1, 0⟩
  | .affineConstant, .upperRightFirst =>
    .leaf ⟨0, 1⟩
  | .affineConstant, .upperRightSecond =>
    .leaf ⟨0, 1⟩
  | .halfDistance, .lowerLeftFirst =>
    .branch .second
      (.branch .second (.leaf ⟨1, 0⟩) (.leaf ⟨110958869479424, 414347⟩))
      (.leaf ⟨3155967738904576, 51394833⟩)
  | .halfDistance, .lowerLeftSecond =>
    .leaf ⟨0, 1⟩
  | .halfDistance, .upperLeft =>
    .leaf ⟨0, 1⟩
  | .halfDistance, .lowerRightFirst =>
    .branch .first
      (.branch .second (.leaf ⟨1036814768930816, 2080699⟩) (.leaf ⟨1, 0⟩))
      (.branch .second
        (.branch .first
          (.leaf ⟨338247610, 1⟩)
          (.branch .second
            (.leaf ⟨0, 1⟩)
            (.branch .second
              (.leaf ⟨0, 1⟩)
              (.branch .first (.leaf ⟨18676396851200, 68963⟩) (.leaf ⟨284397701955584, 1530801⟩)))))
        (.leaf ⟨1, 0⟩))
  | .halfDistance, .lowerRightSecond =>
    .leaf ⟨1, 0⟩
  | .halfDistance, .upperRightFirst =>
    .leaf ⟨0, 1⟩
  | .halfDistance, .upperRightSecond =>
    .leaf ⟨0, 1⟩

end SPR.N7.EndpointCertificate
