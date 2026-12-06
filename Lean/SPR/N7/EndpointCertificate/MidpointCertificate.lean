import SPR.N7.EndpointCertificate.CubePartition
import SPR.N7.EndpointCertificate.MidpointSigns

/-!
# The closed-square certificate for the pure-cubic midpoint

The branches bisect the two square coordinates alternately.
Each leaf uses a fixed positive combination of the three
necessary sign polynomials.
-/

namespace SPR.N7.EndpointCertificate

/-- The five linear combinations used by the midpoint certificate. -/
def midpointComparisons (i : Fin 5) : PowerBasis :=
  let H := midpointCubeExpansion.1
  let N := midpointCubeExpansion.2.1
  let W := midpointCubeExpansion.2.2
  match i with
  | 0 => H
  | 1 => N
  | 2 => W
  | 3 => H + N
  | 4 => 2 * H + N

/-- The common tensor degree of the five comparisons. -/
def midpointDegrees : Index := (20, 10, 0)

/-- The leaf choices of the complete midpoint subdivision. -/
def midpointCertificateTree : CubeTree (Fin 5) :=
  .branch .first
    (.leaf 2)
    (.branch .second
      (.branch .first
        (.leaf 1)
        (.branch .second
          (.leaf 3)
          (.branch .first
            (.leaf 1)
            (.branch .second
              (.leaf 3)
              (.branch .first
                (.leaf 1)
                (.branch .second
                  (.branch .first
                    (.leaf 1)
                    (.leaf 4))
                  (.branch .first
                    (.leaf 1)
                    (.leaf 4))))))))
      (.branch .first
        (.leaf 1)
        (.branch .second
          (.branch .first
            (.leaf 1)
            (.branch .second
              (.branch .first
                (.leaf 1)
                (.branch .second
                  (.branch .first
                    (.leaf 3)
                    (.leaf 0))
                  (.leaf 3)))
              (.leaf 3)))
          (.leaf 3))))

end SPR.N7.EndpointCertificate
