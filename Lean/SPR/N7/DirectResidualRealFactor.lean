import SPR.N7.DirectResidualConjugateReadout
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Deflating the actual real width root on the positive sheet

The negative ordinary width root lies before all three reference poles.
Its positive sheet coordinate is therefore a separate root of the
monic residual cubic. The two remaining coefficients are read directly
from the quadratic cofactor.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The monic cubic after the true real root is removed. -/
theorem lastWordCayley_cubic_deflate {R : ℝ[X]} {r : ℝ}
    (hm : R.Monic) (hd : R.natDegree = 3) (hr : R.eval r = 0) :
    ∃ σ δ : ℝ, R = (X - C r) * lastWordCayleyQuadratic σ δ := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show R.IsRoot r from hr)
  have hQn : Q ≠ 0 := by
    intro hz
    exact hm.ne_zero (by rw [hQ, hz, mul_zero])
  have hQd : Q.natDegree = 2 := by
    rw [hQ, natDegree_mul (monic_X_sub_C r).ne_zero hQn, natDegree_X_sub_C] at hd
    omega
  have hQm : Q.Monic := by
    unfold Monic at hm ⊢
    rw [hQ, leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at hm
    exact hm
  refine ⟨Q.coeff 1, Q.coeff 0, ?_⟩
  have he : Q = lastWordCayleyQuadratic (Q.coeff 1) (Q.coeff 0) := by
    have ht : Q.coeff 2 = 1 := hQd ▸ hQm.coeff_natDegree
    ext i
    by_cases hi : i ≤ 2
    · interval_cases i <;>
        norm_num [lastWordCayleyQuadratic, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, ht]
    · rw [coeff_eq_zero_of_natDegree_lt (hQd ▸ lt_of_not_ge hi)]
      have hi₀ : i ≠ 0 := by omega
      have hi₁ : i ≠ 1 := by omega
      have hi₂ : i ≠ 2 := by omega
      simp [lastWordCayleyQuadratic, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow,
        hi₀, Ne.symm hi₁, hi₂]
  exact hQ.trans (congrArg ((X - C r) * ·) he)

/-- Factoring the actual sextic at its three ordered reference roots
and its actual nonpositive width root retains the same four roots. -/
theorem lastWordCayley_real_residual_factor_nonneg {A s a d e f k T : ℝ} {p : Fin 3 → ℝ}
    (hk : 0 < k) (hp : StrictMono p) (hT : 0 ≤ T) (hp₀ : 0 < p 0)
    (hr : (lastWordCayleySextic A s a d e f k).eval (lastWordCayleyCoordinate A (-T)) = 0)
    (hroots : ∀ i,
      (lastWordCayleySextic A s a d e f k).eval (lastWordCayleyCoordinate A (p i)) = 0) :
    let v : Fin 3 → ℝ := fun i ↦ lastWordCayleyCoordinate A (p i)
    let r := lastWordCayleyCoordinate A (-T)
    ∃ σ δ : ℝ, lastWordCayleySextic A s a d e f k =
      C (-(1 + k)) * ((X - C (v 0)) * (X - C (v 1)) * (X - C (v 2))) *
        ((X - C r) * lastWordCayleyQuadratic σ δ) := by
  let v : Fin 3 → ℝ := fun i ↦ lastWordCayleyCoordinate A (p i)
  let r := lastWordCayleyCoordinate A (-T)
  have hv : StrictMono v := (lastWordCayleyCoordinate_strictMono A).comp hp
  obtain ⟨R, hRm, hRd, hEq⟩ := lastWordCayleySextic_factor hk hv.injective hroots
  have h₁ (i : Fin 3) : r < v i := by
    apply lastWordCayleyCoordinate_strictMono
    exact (neg_nonpos.mpr hT).trans_lt (hp₀.trans_le (hp.monotone (Fin.zero_le i)))
  have hnom : (nodeProduct v).eval r ≠ 0 := by
    simp only [nodeProduct, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (h₁ i).ne
  have hrR : R.eval r = 0 := by
    change (lastWordCayleySextic A s a d e f k).eval r = 0 at hr
    rw [hEq, eval_mul, eval_mul, eval_C] at hr
    exact (mul_eq_zero.mp hr).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hnom)
  obtain ⟨σ, δ, hR⟩ := lastWordCayley_cubic_deflate hRm hRd hrR
  refine ⟨σ, δ, ?_⟩
  change _ = C (-(1 + k)) * ((X - C (v 0)) * (X - C (v 1)) * (X - C (v 2))) *
    ((X - C r) * lastWordCayleyQuadratic σ δ)
  unfold nodeProduct at hEq
  rw [hEq, Fin.prod_univ_three, hR]

/-- Factoring the actual sextic at its three ordered reference roots
and its true negative-width reading retains the same four roots. -/
theorem lastWordCayley_real_residual_factor {A s a d e f k T : ℝ} {p : Fin 3 → ℝ}
    (hk : 0 < k) (hp : StrictMono p) (hT : 0 < T) (hp₀ : 0 < p 0)
    (hr : (lastWordCayleySextic A s a d e f k).eval (lastWordCayleyCoordinate A (-T)) = 0)
    (hroots : ∀ i,
      (lastWordCayleySextic A s a d e f k).eval (lastWordCayleyCoordinate A (p i)) = 0) :
    let v : Fin 3 → ℝ := fun i ↦ lastWordCayleyCoordinate A (p i)
    let r := lastWordCayleyCoordinate A (-T)
    ∃ σ δ : ℝ, lastWordCayleySextic A s a d e f k =
      C (-(1 + k)) * ((X - C (v 0)) * (X - C (v 1)) * (X - C (v 2))) *
        ((X - C r) * lastWordCayleyQuadratic σ δ) :=
  lastWordCayley_real_residual_factor_nonneg hk hp hT.le hp₀ hr hroots

end SPR.N7
