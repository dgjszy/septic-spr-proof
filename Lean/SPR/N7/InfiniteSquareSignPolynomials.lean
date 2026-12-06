import Mathlib.Tactic

/-!
# The eight cleared signs on the infinite exterior cube

All eight entries are polynomials in the three genuine
amplitude coordinates. The same definitions can be
evaluated in the exact sparse power algebra for checking.
-/

namespace SPR.N7

/-- Positive linear denominators of the rational conic chart. -/
def infiniteSquareCubeDenominators {R : Type*}
    [Add R] [Sub R] [Mul R] [Pow R ℕ] (num : ℤ → R) (k h y : R) : R × R × R :=
  let g := k * h
  (num 1 + num 2 * g + k ^ 2, num 1 + k - (num 1 - k) * y ^ 2,
    num 2 * (num 1 + g) * (num 1 + num 2 * g))

/-- The fixed eight polynomial expressions before their
positive common factors are extracted. -/
def infiniteSquareCubeSigns {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ]
    (num : ℤ → R) (k h y : R) (i : Fin 8) : R :=
  let g := k * h
  let dt := (infiniteSquareCubeDenominators num k h y).1
  let Z := (infiniteSquareCubeDenominators num k h y).2.1
  let di := (infiniteSquareCubeDenominators num k h y).2.2
  let T := num 2 * k ^ 2 * (num 1 + g)
  let w := dt - T
  let J := T - g * dt
  let A := num 2 * k * y
  let B := k * (num 1 + k + (num 1 - k) * y ^ 2)
  let N := w * A + dt * B - T * Z
  let F := J * B - g * dt * A
  let F₀ := w * B - g * dt * (Z - B)
  let Ft := J * Z - (w + g * dt) * A
  let en := w * F
  let ed := dt * N
  let I₂ := dt * (Z ^ 2 - A ^ 2)
  let I₁ := (w + num 2 * g * dt) * (Z ^ 2 - A ^ 2)
  let L := T * F * Z ^ 2 - w * A ^ 2 * F₀ - dt * B ^ 2 * Ft
  match i with
  | 0 => J
  | 1 => F
  | 2 => F₀
  | 3 => Ft
  | 4 => (en + g * ed) * I₁ + num 2 * A * Z * di * en + num 2 * A ^ 2 * di * (en - ed)
  | 5 => A ^ 2 * di * ed * dt + I₂ * (num 2 * en * dt -
      ed * (w * (num 1 + num 2 * g) + num 3 * g ^ 2 * dt))
  | 6 => L
  | 7 => L ^ 2 - num 4 * w * dt * A ^ 2 * B ^ 2 * F₀ * Ft

end SPR.N7
