import SPR.N7.EndpointCertificate.BernsteinCube

/-!
# Exact sign polynomials for the pure-cubic midpoint

The entries are polynomials in the two contact gaps. The three
factor identities verify the coefficient data in exact real algebra.
A positive value of every entry is the necessary midpoint condition.
-/

namespace SPR.N7.EndpointCertificate

/-- The fixed polynomial for the lower residual discriminant. -/
def midpointH {R : Type*} [Add R] [Mul R] [Pow R ℕ]
    (num : ℤ → R) (X Y : R) : R :=
  (num 32 * Y ^ 6 + num (-16) * Y ^ 5) * X ^ 6 +
  (num (-16) * Y ^ 6 + num 68 * Y ^ 5 + num (-192) * Y ^ 4 + num 80 * Y ^ 3 +
      num 32 * Y ^ 2 + num (-16) * Y) * X ^ 5 +
  (num (-192) * Y ^ 5 + num 416 * Y ^ 4 + num (-208) * Y ^ 3 + num 8 * Y ^ 2 +
      num 8 * Y) * X ^ 4 +
  (num 80 * Y ^ 5 + num (-208) * Y ^ 4 + num 290 * Y ^ 3 + num (-196) * Y ^ 2 +
      num 47 * Y) * X ^ 3 +
  (num 32 * Y ^ 5 + num 8 * Y ^ 4 + num (-196) * Y ^ 3 + num 164 * Y ^ 2 +
      num (-36) * Y) * X ^ 2 +
  (num (-16) * Y ^ 5 + num 8 * Y ^ 4 + num 47 * Y ^ 3 + num (-36) * Y ^ 2 +
      num 14 * Y + num (-4)) * X +
  (num (-4) * Y + num 2)

/-- The fixed polynomial for the two early price roots. -/
def midpointN {R : Type*} [Add R] [Mul R] [Pow R ℕ]
    (num : ℤ → R) (X Y : R) : R :=
  (num 16 * Y ^ 10 + num (-96) * Y ^ 9 + num 80 * Y ^ 8) * X ^ 10 +
  (num (-96) * Y ^ 10 + num 360 * Y ^ 9 + num (-328) * Y ^ 8 + num 576 * Y ^ 7 +
      num (-704) * Y ^ 6 + num 192 * Y ^ 5) * X ^ 9 +
  (num 80 * Y ^ 10 + num (-328) * Y ^ 9 + num 1345 * Y ^ 8 +
      num (-3936) * Y ^ 7 + num 3760 * Y ^ 6 + num (-1280) * Y ^ 5 +
      num 704 * Y ^ 4 + num (-384) * Y ^ 3 + num 64 * Y ^ 2) * X ^ 8 +
  (num 576 * Y ^ 9 + num (-3936) * Y ^ 8 + num 8528 * Y ^ 7 +
      num (-7176) * Y ^ 6 + num 4164 * Y ^ 5 + num (-3936) * Y ^ 4 +
      num 1888 * Y ^ 3 + num (-288) * Y ^ 2) * X ^ 7 +
  (num (-704) * Y ^ 9 + num 3760 * Y ^ 8 + num (-7176) * Y ^ 7 +
      num 7660 * Y ^ 6 + num (-7348) * Y ^ 5 + num 6704 * Y ^ 4 +
      num (-2688) * Y ^ 3 + num 356 * Y ^ 2) * X ^ 6 +
  (num 192 * Y ^ 9 + num (-1280) * Y ^ 8 + num 4164 * Y ^ 7 +
      num (-7348) * Y ^ 6 + num 6088 * Y ^ 5 + num (-4420) * Y ^ 4 +
      num 2184 * Y ^ 3 + num (-680) * Y ^ 2 + num 96 * Y) * X ^ 5 +
  (num 704 * Y ^ 8 + num (-3936) * Y ^ 7 + num 6704 * Y ^ 6 +
      num (-4420) * Y ^ 5 + num 4942 * Y ^ 4 + num (-4416) * Y ^ 3 +
      num 1780 * Y ^ 2 + num (-248) * Y) * X ^ 4 +
  (num (-384) * Y ^ 8 + num 1888 * Y ^ 7 + num (-2688) * Y ^ 6 +
      num 2184 * Y ^ 5 + num (-4416) * Y ^ 4 + num 3656 * Y ^ 3 +
      num (-1128) * Y ^ 2 + num 108 * Y) * X ^ 3 +
  (num 64 * Y ^ 8 + num (-288) * Y ^ 7 + num 356 * Y ^ 6 + num (-680) * Y ^ 5 +
      num 1780 * Y ^ 4 + num (-1128) * Y ^ 3 + num 316 * Y ^ 2 + num (-100) * Y +
      num 20) * X ^ 2 +
  (num 96 * Y ^ 5 + num (-248) * Y ^ 4 + num 108 * Y ^ 3 + num (-100) * Y ^ 2 +
      num 72 * Y + num (-12)) * X +
  (num 20 * Y ^ 2 + num (-12) * Y + num 1)

/-- The fixed polynomial for the position of the early roots. -/
def midpointW {R : Type*} [Add R] [Mul R] [Pow R ℕ]
    (num : ℤ → R) (X Y : R) : R :=
  (num (-4) * Y ^ 5 + num 8 * Y ^ 4) * X ^ 5 +
  (num 8 * Y ^ 5 + num (-13) * Y ^ 4 + num 8 * Y ^ 3 + num (-24) * Y ^ 2 +
      num 8 * Y) * X ^ 4 +
  (num 8 * Y ^ 4 + num (-52) * Y ^ 3 + num 80 * Y ^ 2 + num (-22) * Y) * X ^ 3 +
  (num (-24) * Y ^ 4 + num 80 * Y ^ 3 + num (-74) * Y ^ 2 + num 14 * Y) * X ^ 2 +
  (num 8 * Y ^ 4 + num (-22) * Y ^ 3 + num 14 * Y ^ 2 + num (-4) * Y + num 2) * X +
  (num 2 * Y + num (-1))

/-- The three sign polynomials of the pure-cubic midpoint. -/
def midpointSigns {R : Type*} [Add R] [Mul R] [Pow R ℕ]
    (num : ℤ → R) (X Y : R) : R × R × R :=
  (midpointH num X Y, midpointN num X Y, midpointW num X Y)

/-- The scaled spectral and price coefficients at the pure-cubic
midpoint, written without division by the contact gaps. -/
def midpointScaledReadings (X Y : ℝ) : ℝ × ℝ × ℝ :=
  let a := X * Y
  let S := 2 - X - Y
  let p := S - 1 + a
  let b := 2 * (X + Y) - 6 * a + 2 * a ^ 3
  let d₀ := 1 - (1 + 4 * S) * a ^ 2
  let d := a * d₀
  let e := 2 * a * b
  let V := 2 * a * (b - d)
  let σ := a * b + V
  let W := a * (b - d)
  let i₁ := 2 * S * e - σ
  let i₀ := d₀ - e - i₁
  let h₂ := i₀ - 3 * S ^ 2 * e + 2 * p * e + 2 * S * σ - W
  let h₁ := 2 * (1 - S) * h₂ - 4 * S ^ 3 * e + 6 * p * S * e +
    (3 * S ^ 2 - 2 * p) * σ - 2 * S * W
  let h₀ := p ^ 2 * i₀
  let n₂ := e * (1 - (1 + S) * a)
  let n₁ := a * ((p - S) * i₀ + p * i₁) - W * (1 - a)
  let n₀ := a * p * i₀
  (4 * h₀ * h₂ - h₁ ^ 2, n₁ ^ 2 - 4 * n₀ * n₂, n₁ + n₂)

/-- The factored spectral signs are obtained by exact polynomial
identities with the unnormalized coefficient expressions. -/
theorem midpointSigns_factor (X Y : ℝ) :
    let q := midpointSigns (fun z : ℤ ↦ (z : ℝ)) X Y
    midpointScaledReadings X Y =
      (4 * X * Y * (1 - X) ^ 4 * (1 - Y) ^ 4 * q.1,
        (X * Y) ^ 2 * q.2.1, X * Y * q.2.2) := by
  dsimp only [midpointScaledReadings, midpointSigns, midpointH, midpointN, midpointW]
  congr 1
  · push_cast
    ring
  · congr 1 <;> push_cast <;> ring

/-- The sparse exact rational expansions in the closed square. -/
def midpointCubeExpansion : PowerBasis × PowerBasis × PowerBasis :=
  let x := PowerBasis.constant (1 / 2) * PowerBasis.monomial (1, 0, 0)
  let y := x * PowerBasis.monomial (0, 1, 0)
  midpointSigns (fun z : ℤ ↦ PowerBasis.constant z) x y

/-- Both contact gaps use the same square coordinate scaling. -/
theorem midpointCubeExpansion_eval (r s t : ℝ) :
    (midpointCubeExpansion.1.eval r s t, midpointCubeExpansion.2.1.eval r s t,
      midpointCubeExpansion.2.2.eval r s t) =
      midpointSigns (fun z : ℤ ↦ (z : ℝ)) (r / 2) (r * s / 2) := by
  simp only [midpointCubeExpansion, midpointSigns, midpointH, midpointN, midpointW,
    PowerBasis.eval_constant, PowerBasis.eval_monomial, PowerBasis.eval_add, PowerBasis.eval_mul,
    PowerBasis.eval_pow, PowerBasis.power, Rat.cast_intCast, pow_one, pow_zero,
    mul_one, one_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  rw [show (1 / 2 : ℝ) * r = r / 2 by ring, show r / 2 * s = r * s / 2 by ring]

end SPR.N7.EndpointCertificate
