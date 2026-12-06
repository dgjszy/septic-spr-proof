import SPR.N7.InfiniteSquareSignPolynomials
import SPR.N7.EndpointCertificate.InfiniteSquarePrimitiveData


/-!
# The positive factors of each infinite-exterior comparison

The primitive coefficients are tied to the actual eight inequalities
by a checked trivariate identity. All removed factors are strictly
positive throughout the original open amplitude cube.
-/

namespace SPR.N7.EndpointCertificate

/-- The product of the fixed coordinate factors shared by the raw inequality. -/
def infinitePrimitiveFactor {R : Type*}
    [Add R] [Sub R] [Mul R] [Pow R ℕ] (num : ℤ → R) (k h y : R) (i : Fin 8) : R :=
  let (a, b, c, d, e) := infinitePrimitiveFactors i
  num (infinitePrimitiveContent i : ℤ) * k ^ a * (num 1 - k) ^ b *
    (num 1 + k) ^ c * (num 1 + y) ^ d * (infiniteSquareCubeDenominators num k h y).1 ^ e

/-- The open-cube point makes all discarded factors positive. -/
theorem infinitePrimitiveFactor_pos {k h y : ℝ} (hk : k ∈ Set.Ioo 0 1)
    (hh : h ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (i : Fin 8) :
    0 < infinitePrimitiveFactor (fun n : ℤ ↦ (n : ℝ)) k h y i := by
  have hN : 0 < (infinitePrimitiveContent i : ℝ) := by
    fin_cases i <;> norm_num [infinitePrimitiveContent]
  unfold infinitePrimitiveFactor
  obtain ⟨a, b, c, d, e⟩ := infinitePrimitiveFactors i
  simp only [Int.cast_natCast, Int.cast_one, infiniteSquareCubeDenominators]
  positivity [hk.1, hh.1, sub_pos.mpr hk.2, hy.1]

end SPR.N7.EndpointCertificate
