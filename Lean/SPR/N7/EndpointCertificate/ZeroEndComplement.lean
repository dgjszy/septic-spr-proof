import SPR.N7.EndpointCertificate.ZeroEndControls

/-!
# Strict positivity of the zero-end complement

The control-net check for `A_*` gives strict positivity on the whole
closed parameter region, using the exact cube parametrization.
-/

namespace SPR.N7.EndpointCertificate

/-- The complement `A_*` of equation (20) is strictly positive on the
closed zero-end parameter region. -/
theorem zeroEndComplement_pos {c k ℓ : ℝ} (hk : k ∈ Set.Icc 0 (5 / 6))
    (hc : c ∈ Set.Icc (k / 2) (3 / 4)) (hℓ : ℓ ∈ Set.Icc 0 (5 / 7)) :
    0 < (zeroEndPolynomials (fun q : ℚ ↦ (q : ℝ)) c k ℓ).1 := by
  obtain ⟨u, hu, v, hv, w, hw, heqk, heqc, heqℓ⟩ := zeroEnd_parameters_on_cube hk hc hℓ
  have h := controls_pos zeroEndExpansion.1 (n := 6) (m := 16) (l := 5)
    zeroEndComplement_checked.1 zeroEndComplement_checked.2 hu hv hw
  have he := congrArg Prod.fst (zeroEndExpansion_eval u v w)
  change zeroEndExpansion.1.eval u v w =
    (zeroEndCubePolynomials (fun q : ℚ ↦ (q : ℝ)) u v w).1 at he
  rw [he] at h
  simp only [zeroEndCubePolynomials, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
  rw [← heqk, ← heqℓ, show (1 / 2 : ℝ) * k = k / 2 by ring, ← heqc] at h
  exact h

end SPR.N7.EndpointCertificate
