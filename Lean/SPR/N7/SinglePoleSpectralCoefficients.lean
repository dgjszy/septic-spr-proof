import SPR.N7.SinglePoleWidthMoments

/-!
# The exact spectral coefficient readout on a moving contact pair

The constant term and the powers three and four recover the
lower quadratic from the ordinary cubic width and the early
quadratic. These formulas provide continuous real coordinates
for the midpoint compact family.
-/

namespace SPR.N7

open Polynomial

/-- The constant, linear and quadratic coefficients of the lower
residual are determined by the same ordinary width coefficients. -/
theorem singlePole_spectral_lower_readout {u l m v : ℝ} {H I U : ℝ[X]}
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U = singlePoleContactPair l m ^ 2 * I) :
    let s := l + m
    let p := l * m
    let σ := u + v
    let g := u * v
    H.coeff 0 = p ^ 2 * I.coeff 0 ∧
    H.coeff 2 = I.coeff 0 - 2 * s * I.coeff 1 + (s ^ 2 + 2 * p) * I.coeff 2 -
      (U.coeff 1 - σ * U.coeff 2 + g * U.coeff 3) ∧
    H.coeff 1 = 2 * H.coeff 2 - 2 * s * I.coeff 0 + (s ^ 2 + 2 * p) * I.coeff 1 -
      2 * s * p * I.coeff 2 - (U.coeff 0 - σ * U.coeff 1 + g * U.coeff 2) := by
  let s := l + m
  let p := l * m
  let σ := u + v
  let g := u * v
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  have hGform : G ^ 2 = X ^ 4 - C (2 * s) * X ^ 3 + C (s ^ 2 + 2 * p) * X ^ 2 -
      C (2 * s * p) * X + C (p ^ 2) := by
    unfold G singlePoleContactPair s p
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hTform : T = X ^ 3 - C σ * X ^ 2 + C g * X := by
    unfold T singlePoleReference σ g
    rw [map_add, map_mul]
    ring
  have hG : G ^ 2 * I = X ^ 4 * I - C (2 * s) * X ^ 3 * I + C (s ^ 2 + 2 * p) * X ^ 2 * I -
      C (2 * s * p) * X * I + C (p ^ 2) * I := by rw [hGform]; ring
  have hT : T * U = X ^ 3 * U - C σ * X ^ 2 * U + C g * X * U := by rw [hTform]; ring
  have hHform : (1 - X) ^ 2 * H = X ^ 2 * H - C 2 * X * H + H := by
    rw [map_ofNat]
    ring
  have hRead := hS
  change (1 - X) ^ 2 * H + T * U = G ^ 2 * I at hRead
  rw [hG, hT, hHform] at hRead
  have hRead₀ := congrArg (fun Q : ℝ[X] ↦ Q.coeff 0) hRead
  have hRead₃ := congrArg (fun Q : ℝ[X] ↦ Q.coeff 3) hRead
  have hRead₄ := congrArg (fun Q : ℝ[X] ↦ Q.coeff 4) hRead
  have hh₃ : H.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hH.trans_lt (by decide))
  have hh₄ : H.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (hH.trans_lt (by decide))
  have hi₃ : I.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hI.trans_lt (by decide))
  have hi₄ : I.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (hI.trans_lt (by decide))
  simp only [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul,
    coeff_X_mul_zero] at hRead₀ hRead₃ hRead₄
  norm_num [hh₃, hh₄, hi₃, hi₄] at hRead₀ hRead₃ hRead₄
  exact ⟨hRead₀, by linarith only [hRead₄], by linarith only [hRead₃]⟩

end SPR.N7
