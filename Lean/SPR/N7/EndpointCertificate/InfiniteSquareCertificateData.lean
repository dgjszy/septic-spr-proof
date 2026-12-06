import SPR.N7.EndpointCertificate.CubePartition

/-!
# Exact dyadic partitions for the three infinite-exterior charts

A leaf carries at most two nonnegative integer comparison weights.
The signs of their combined Bernstein coefficients are checked
separately on the precise subcube represented by its tree path.
-/

namespace SPR.N7.EndpointCertificate

/-- A nonnegative combination of two ordered price comparisons. -/
structure InfiniteSquareWeights where
  first : Fin 8
  firstWeight : ℕ
  second : Fin 8
  secondWeight : ℕ

/-- The common tensor degrees for the three possible maximum coordinates. -/
def infiniteChartDegree : Fin 3 → Index
  | 0 => (23, 6, 11)
  | 1 => (23, 10, 11)
  | 2 => (23, 10, 6)

/-- The removed common radial exponent of each chart comparison. -/
def infiniteChartRadialPower : Fin 8 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 2

/-- The exact binary coverage and every fixed integer comparison weight. -/
def infiniteChartTree : Fin 3 → CubeTree InfiniteSquareWeights
  | 0 =>
    .branch .first
      (.branch .third
        (.branch .first
          (.leaf ⟨6, 1, 4, 0⟩)
          (.branch .third
            (.leaf ⟨5, 18188, 6, 111275⟩)
            (.branch .second
              (.leaf ⟨7, 1, 4, 0⟩)
              (.branch .first
                (.leaf ⟨6, 13708000, 7, 4960457⟩)
                (.branch .second
                  (.leaf ⟨7, 1, 4, 0⟩)
                  (.leaf ⟨5, 4310288, 7, 1850129⟩))))))
        (.branch .first
          (.leaf ⟨7, 1, 4, 0⟩)
          (.branch .second
            (.branch .third
              (.leaf ⟨7, 1, 4, 0⟩)
              (.leaf ⟨5, 11553168, 7, 796417⟩))
            (.branch .first
              (.leaf ⟨7, 1, 4, 0⟩)
              (.branch .third
                (.leaf ⟨5, 12436128, 7, 1077053⟩)
                (.leaf ⟨5, 5244896, 7, 156227⟩))))))
      (.branch .third
        (.branch .second
          (.branch .first
            (.branch .first
              (.branch .third
                (.leaf ⟨5, 792226, 6, 5376661⟩)
                (.leaf ⟨5, 2669348, 7, 1402081⟩))
              (.leaf ⟨5, 269513, 6, 277210⟩))
            (.leaf ⟨5, 1, 4, 0⟩))
          (.branch .first
            (.leaf ⟨5, 194781, 6, 164203⟩)
            (.leaf ⟨5, 1, 4, 0⟩)))
        (.branch .second
          (.branch .first
            (.branch .third
              (.branch .first
                (.leaf ⟨5, 2483864, 7, 216329⟩)
                (.leaf ⟨5, 1, 4, 0⟩))
              (.branch .second
                (.branch .first
                  (.branch .second
                    (.branch .first
                      (.leaf ⟨7, 1, 4, 0⟩)
                      (.branch .third
                        (.leaf ⟨5, 10462912, 7, 414177⟩)
                        (.branch .second
                          (.branch .first
                            (.branch .third
                              (.leaf ⟨5, 6164832, 7, 583243⟩)
                              (.leaf ⟨4, 34409280, 7, 3977687⟩))
                            (.leaf ⟨4, 1533386, 5, 14428491⟩))
                          (.branch .first
                            (.branch .third
                              (.leaf ⟨5, 30541760, 7, 1005193⟩)
                              (.branch .first
                                (.leaf ⟨5, 3667192, 7, 78691⟩)
                                (.leaf ⟨5, 1, 4, 0⟩)))
                            (.leaf ⟨5, 1, 4, 0⟩)))))
                    (.branch .first
                      (.leaf ⟨5, 20138528, 7, 578455⟩)
                      (.leaf ⟨5, 1, 4, 0⟩)))
                  (.leaf ⟨5, 1, 4, 0⟩))
                (.branch .first
                  (.leaf ⟨5, 31865216, 7, 388531⟩)
                  (.leaf ⟨3, 1, 4, 0⟩))))
            (.leaf ⟨3, 1, 4, 0⟩))
          (.leaf ⟨5, 1, 4, 0⟩)))
  | 1 =>
    .branch .first
      (.branch .second
        (.branch .first
          (.leaf ⟨6, 10733056, 7, 289695⟩)
          (.branch .third
            (.leaf ⟨6, 5972952, 7, 388741⟩)
            (.branch .second
              (.leaf ⟨7, 1, 4, 0⟩)
              (.branch .first
                (.leaf ⟨7, 1, 4, 0⟩)
                (.branch .third
                  (.leaf ⟨7, 1, 4, 0⟩)
                  (.leaf ⟨5, 55765504, 7, 1419387⟩))))))
        (.branch .third
          (.branch .first
            (.leaf ⟨6, 1, 4, 0⟩)
            (.branch .third
              (.leaf ⟨5, 190917, 6, 1000760⟩)
              (.branch .second
                (.leaf ⟨6, 15772096, 7, 18358927⟩)
                (.branch .first
                  (.leaf ⟨6, 13708000, 7, 4960457⟩)
                  (.leaf ⟨5, 13331040, 7, 5192741⟩)))))
          (.branch .first
            (.leaf ⟨7, 1, 4, 0⟩)
            (.branch .first
              (.leaf ⟨7, 1, 4, 0⟩)
              (.branch .second
                (.branch .third
                  (.leaf ⟨5, 16099232, 7, 1423939⟩)
                  (.leaf ⟨5, 41470656, 7, 966145⟩))
                (.branch .third
                  (.leaf ⟨5, 31662304, 7, 2122571⟩)
                  (.leaf ⟨5, 27105024, 7, 487963⟩)))))))
      (.branch .third
        (.branch .second
          (.branch .third
            (.branch .first
              (.branch .second
                (.branch .first
                  (.leaf ⟨6, 2033176, 7, 127965⟩)
                  (.branch .third
                    (.leaf ⟨5, 510527, 6, 6738910⟩)
                    (.leaf ⟨5, 1887374, 7, 1920271⟩)))
                (.leaf ⟨5, 779635, 6, 3512608⟩))
              (.leaf ⟨5, 1, 4, 0⟩))
            (.branch .first
              (.branch .first
                (.leaf ⟨5, 7803920, 7, 1633377⟩)
                (.leaf ⟨5, 4684480, 7, 321179⟩))
              (.leaf ⟨5, 1, 4, 0⟩)))
          (.branch .third
            (.branch .second
              (.leaf ⟨5, 898127, 6, 1387660⟩)
              (.leaf ⟨5, 1, 4, 0⟩))
            (.leaf ⟨5, 911195, 6, 267988⟩)))
        (.branch .second
          (.branch .first
            (.branch .third
              (.branch .first
                (.leaf ⟨5, 3288432, 7, 125819⟩)
                (.leaf ⟨5, 1, 4, 0⟩))
              (.branch .second
                (.branch .first
                  (.branch .third
                    (.branch .first
                      (.leaf ⟨5, 27734656, 7, 635889⟩)
                      (.branch .second
                        (.branch .third
                          (.leaf ⟨5, 63292096, 7, 789629⟩)
                          (.branch .first
                            (.leaf ⟨5, 31846144, 7, 294775⟩)
                            (.leaf ⟨5, 1, 4, 0⟩)))
                        (.leaf ⟨5, 1, 4, 0⟩)))
                    (.branch .first
                      (.branch .second
                        (.branch .first
                          (.leaf ⟨7, 1, 4, 0⟩)
                          (.branch .third
                            (.branch .second
                              (.leaf ⟨4, 124181376, 7, 19682075⟩)
                              (.branch .first
                                (.leaf ⟨4, 33381056, 7, 11201155⟩)
                                (.branch .third
                                  (.leaf ⟨5, 34296256, 7, 515613⟩)
                                  (.leaf ⟨4, 55501760, 7, 3448613⟩))))
                            (.leaf ⟨4, 97550336, 7, 6419077⟩)))
                        (.branch .first
                          (.branch .second
                            (.leaf ⟨4, 37218560, 7, 5201021⟩)
                            (.branch .third
                              (.leaf ⟨5, 59762368, 7, 1329689⟩)
                              (.branch .first
                                (.leaf ⟨4, 8950640, 7, 1323819⟩)
                                (.branch .second
                                  (.leaf ⟨4, 41583616, 7, 3393033⟩)
                                  (.branch .third
                                    (.leaf ⟨5, 1, 4, 0⟩)
                                    (.leaf ⟨4, 8010880, 7, 396623⟩))))))
                          (.branch .third
                            (.branch .second
                              (.branch .first
                                (.branch .third
                                  (.leaf ⟨5, 51680768, 7, 1251751⟩)
                                  (.branch .second
                                    (.leaf ⟨4, 6867904, 7, 645135⟩)
                                    (.leaf ⟨5, 15134608, 7, 143461⟩)))
                                (.leaf ⟨5, 1, 4, 0⟩))
                              (.leaf ⟨5, 1, 4, 0⟩))
                            (.leaf ⟨4, 29504, 7, 1393⟩))))
                      (.leaf ⟨4, 122673280, 7, 5446931⟩)))
                  (.leaf ⟨4, 1, 4, 0⟩))
                (.branch .third
                  (.leaf ⟨5, 1, 4, 0⟩)
                  (.branch .first
                    (.branch .first
                      (.branch .second
                        (.branch .first
                          (.leaf ⟨5, 51533120, 7, 387747⟩)
                          (.leaf ⟨5, 1, 4, 0⟩))
                        (.leaf ⟨5, 1, 4, 0⟩))
                      (.leaf ⟨4, 1, 4, 0⟩))
                    (.leaf ⟨1, 1, 4, 0⟩)))))
            (.leaf ⟨1, 1, 4, 0⟩))
          (.leaf ⟨3, 40152924160, 5, 9308792493⟩)))
  | 2 =>
    .branch .first
      (.branch .second
        (.branch .first
          (.leaf ⟨7, 1, 4, 0⟩)
          (.branch .third
            (.leaf ⟨7, 1, 4, 0⟩)
            (.leaf ⟨5, 47574976, 7, 1225865⟩)))
        (.branch .third
          (.leaf ⟨5, 11319328, 7, 654375⟩)
          (.branch .first
            (.leaf ⟨7, 1, 4, 0⟩)
            (.branch .first
              (.leaf ⟨7, 1, 4, 0⟩)
              (.leaf ⟨5, 26819392, 7, 641901⟩)))))
      (.branch .third
        (.branch .second
          (.leaf ⟨4, 968032, 7, 52137⟩)
          (.branch .second
            (.branch .third
              (.leaf ⟨4, 4956112, 7, 306735⟩)
              (.branch .first
                (.leaf ⟨4, 3371132, 7, 261769⟩)
                (.leaf ⟨4, 1, 4, 0⟩)))
            (.branch .first
              (.branch .third
                (.branch .first
                  (.leaf ⟨4, 4028960, 7, 414021⟩)
                  (.leaf ⟨4, 6307040, 7, 393199⟩))
                (.branch .first
                  (.branch .third
                    (.branch .second
                      (.leaf ⟨4, 15779840, 7, 1475507⟩)
                      (.branch .first
                        (.branch .second
                          (.leaf ⟨4, 15355040, 7, 1553549⟩)
                          (.leaf ⟨5, 37350528, 7, 818153⟩))
                        (.leaf ⟨4, 2651232, 7, 130325⟩)))
                    (.branch .second
                      (.leaf ⟨4, 7946896, 7, 782827⟩)
                      (.branch .first
                        (.leaf ⟨5, 14090480, 7, 238709⟩)
                        (.leaf ⟨3, 1, 4, 0⟩))))
                  (.leaf ⟨4, 1, 4, 0⟩)))
              (.leaf ⟨3, 1, 4, 0⟩))))
        (.branch .second
          (.branch .first
            (.leaf ⟨4, 15880640, 7, 792289⟩)
            (.leaf ⟨4, 1, 4, 0⟩))
          (.branch .second
            (.branch .first
              (.branch .third
                (.branch .first
                  (.branch .third
                    (.leaf ⟨4, 14612256, 7, 1224035⟩)
                    (.branch .second
                      (.leaf ⟨4, 5511664, 7, 392781⟩)
                      (.branch .first
                        (.branch .third
                          (.branch .second
                            (.leaf ⟨4, 8819440, 7, 707743⟩)
                            (.branch .first
                              (.leaf ⟨5, 14354992, 7, 258939⟩)
                              (.leaf ⟨4, 1, 4, 0⟩)))
                          (.branch .second
                            (.branch .first
                              (.branch .third
                                (.leaf ⟨4, 1937894, 7, 159545⟩)
                                (.leaf ⟨5, 63524352, 7, 818645⟩))
                              (.leaf ⟨4, 1, 4, 0⟩))
                            (.leaf ⟨5, 1, 4, 0⟩)))
                        (.leaf ⟨4, 1, 4, 0⟩))))
                  (.leaf ⟨4, 1, 4, 0⟩))
                (.branch .first
                  (.branch .third
                    (.branch .second
                      (.leaf ⟨4, 3968376, 7, 226627⟩)
                      (.leaf ⟨5, 1, 4, 0⟩))
                    (.leaf ⟨4, 1, 4, 0⟩))
                  (.leaf ⟨3, 1, 4, 0⟩)))
              (.leaf ⟨3, 1, 4, 0⟩))
            (.branch .first
              (.branch .third
                (.branch .first
                  (.branch .third
                    (.branch .second
                      (.branch .first
                        (.branch .second
                          (.branch .third
                            (.leaf ⟨4, 1772752, 7, 163393⟩)
                            (.leaf ⟨5, 2423296, 7, 29479⟩))
                          (.leaf ⟨5, 33781376, 7, 454385⟩))
                        (.leaf ⟨3, 1, 4, 0⟩))
                      (.leaf ⟨5, 1, 4, 0⟩))
                    (.leaf ⟨5, 1, 4, 0⟩))
                  (.leaf ⟨3, 1, 4, 0⟩))
                (.leaf ⟨3, 1, 4, 0⟩))
              (.leaf ⟨1, 1, 4, 0⟩)))))

end SPR.N7.EndpointCertificate
