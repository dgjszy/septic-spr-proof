import SPR.N7.EndpointCertificate.BernsteinCube

/-!
# The two terminal polynomials of the original zero-end comparison

These are the two expressions in equation (20) of the zero-end proof.
The same formula defines the real expressions and the rational power
expansions after mapping the parameter region to a closed cube.
-/

namespace SPR.N7.EndpointCertificate

/-- The two sign expressions in the terminal zero-end comparison. The
argument `num` interprets rational constants in the chosen arithmetic. -/
def zeroEndPolynomials {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ]
    (num : ℚ → R) (c k ℓ : R) : R × R :=
  let h := num 1 - c
  let t := k ^ 2
  let x := (num 1 + ℓ) * t
  let d := num 1 + (c + ℓ) * t
  let dh := num 1 + h * t
  let dc := num 1 + c * ℓ * t
  let q := d ^ 2 + num 4 * h * t
  let line := num 1 + (c - (num 1 - num 2 * c) * ℓ) * t
  let b₀ := h + c ^ 2 * t
  let w := num 7 + num 10 * x
  let excess := num 1 + (ℓ - num 2) * t - (c * ℓ + c ^ 2) * t ^ 2
  let den := w * (num 1 + num 2 * h ^ 2 +
    (c * (num 1 + num 2 * ℓ) + num 2 * h * c * (num 1 + c)) * t) + num 21 * h ^ 2 * t
  let C₀ := line * q * den
  let C₁ := num 4 * h * dc * w * (q - ℓ * (num 1 + ℓ) * t * d)
  let B₁ := (num 2 + num 4 * h + num 3 * c ^ 2 * t) * (num 7 + num 3 * ℓ)
  let B₂ := num 21 * (num 2 + (h + c * ℓ) * t)
  let complement := C₀ - t * C₁
  (complement,
    num 2 * B₁ * dh ^ 2 * dc * complement -
      k * B₂ * ((num 1 + ℓ) * excess * C₀ + dh * (dh * dc + b₀ * x) * C₁))

/-- The parameter substitution for the closed cube. -/
def zeroEndCubePolynomials {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ]
    (num : ℚ → R) (u v w : R) : R × R :=
  let k := num (5 / 6) * v
  let half := num (1 / 2) * k
  let c := half + (num (3 / 4) - half) * u
  zeroEndPolynomials num c k (num (5 / 7) * w)

/-- The rational power expansions of the two zero-end polynomials. -/
def zeroEndExpansion : PowerBasis × PowerBasis :=
  zeroEndCubePolynomials PowerBasis.constant
    (PowerBasis.monomial (1, 0, 0)) (PowerBasis.monomial (0, 1, 0))
    (PowerBasis.monomial (0, 0, 1))

/-- The two exact rational expansions represent the real polynomials on
the cube parametrization. -/
theorem zeroEndExpansion_eval (u v w : ℝ) :
    (zeroEndExpansion.1.eval u v w, zeroEndExpansion.2.eval u v w) =
      zeroEndCubePolynomials (fun q : ℚ ↦ (q : ℝ)) u v w := by
  simp [zeroEndExpansion, zeroEndCubePolynomials, zeroEndPolynomials, PowerBasis.power]

/-- Every point of the closed terminal parameter region comes from a
point of the closed cube. -/
theorem zeroEnd_parameters_on_cube {c k ℓ : ℝ} (hk : k ∈ Set.Icc 0 (5 / 6))
    (hc : c ∈ Set.Icc (k / 2) (3 / 4)) (hℓ : ℓ ∈ Set.Icc 0 (5 / 7)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1,
      k = 5 / 6 * v ∧ c = k / 2 + (3 / 4 - k / 2) * u ∧ ℓ = 5 / 7 * w := by
  have hd : 0 < (3 : ℝ) / 4 - k / 2 := by linarith [hk.2]
  have hu₀ : 0 ≤ (c - k / 2) / (3 / 4 - k / 2) :=
    div_nonneg (sub_nonneg.mpr hc.1) hd.le
  have hu₁ : (c - k / 2) / (3 / 4 - k / 2) ≤ 1 := by
    apply (div_le_iff₀ hd).2
    linarith [hc.2]
  refine ⟨(c - k / 2) / (3 / 4 - k / 2), ⟨hu₀, hu₁⟩,
    6 * k / 5, ⟨by linarith [hk.1], by linarith [hk.2]⟩,
    7 * ℓ / 5, ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩, by ring, ?_, by ring⟩
  rw [mul_comm (3 / 4 - k / 2), div_mul_cancel₀ _ hd.ne']
  ring

end SPR.N7.EndpointCertificate
