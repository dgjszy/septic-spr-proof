import SPR.N7.EndpointCertificate.IntegerPowerReadouts

/-!
# The degree `(12,20,10)` price of the last direct branch

This is the original scalar price after its positive denominators
are cleared. Its factorized expression is shared by the real
estimate and the ordinary integer certificate.
-/

namespace SPR.N7.EndpointCertificate

/-- The terminal polynomial of the direct late comparison. -/
def directEndPrice {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ]
    (C : ℤ → R) (c k H : R) : R :=
  let h := C 1 - c
  let X := k * (k + H)
  let Dc := C 1 + c * H * k
  let Dh := C 1 + h * k ^ 2
  let Db := Dc * Dh
  let B₀ := h + c ^ 2 * k ^ 2
  let A := C 1 + c * k ^ 2 + H * k
  let U := A + H * k
  let Z₁ := U - h * H * k
  let Δ := A ^ 2 + C 4 * h * k ^ 2
  let L := C 1 + (C 2 * c - C 1) * H * k + c * k ^ 2
  let E := C 1 + H * k - C 2 * k ^ 2 - c * H * k ^ 3 - c ^ 2 * k ^ 4
  let D := U + c * k ^ 2
  let D₀ := C 1 + c * k ^ 2 + C 2 * c * H * k
  let D₁ := D * (C 2 * h ^ 2 + C 2 * c * h * (C 1 + c) * k ^ 2) -
    C 4 * c * h * k ^ 2 * B₀
  let j₀ := (C 3 * D₀ * D + C 2 * D₁) * L
  let j₁ := C 10 * h * Dc * D
  let N₀ := C 2 * Δ * (C 2 * j₁ * (X * U + k * H * Z₁) + U * j₀)
  let N₁ := C 3 * j₁ * (U * Δ - C 2 * H * k * Z₁ * A)
  let B₁ := C 2 * (C 4 + C 11 * B₀) * (C 9 * k + C 5 * H)
  let B₂ := C 15 * (Dc + Dh) * (C 9 * k + H)
  C 2 * B₁ * Dh * Db * (N₀ - X * N₁) -
    (k + H) * B₂ * (E * N₀ + N₁ * Dh * (Db + B₀ * X))

end SPR.N7.EndpointCertificate
