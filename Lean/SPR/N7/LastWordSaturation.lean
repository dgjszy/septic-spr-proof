import SPR.N7.EightTailSaturation
import SPR.N7.EndpointReferenceSpectra

/-!
# Saturation of the upper spectrum at three true contacts

A degree-at-most-six nonnegative spectrum with three distinct
positive contacts is a positive constant times their cubic
square. The matching two-contact lower spectrum uses the
already verified quadratic residual factorization.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- A weak sextic spectrum with three positive contacts has
one positive constant and no remaining polynomial factor. -/
theorem lastWord_three_contact_factor {S : ℝ[X]} (hdeg : S.natDegree ≤ 6)
    (hpos : 0 < S.eval 0) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ S.eval x)
    {a b e : ℝ} (ha : 0 < a) (hab : a < b) (hbe : b < e)
    (hSa : S.eval a = 0) (hSb : S.eval b = 0) (hSe : S.eval e = 0) :
    ∃ γ : ℝ, 0 < γ ∧ S = C γ * (((X - C a) * (X - C b)) * (X - C e)) ^ 2 := by
  let G : ℝ[X] := ((X - C a) * (X - C b)) * (X - C e)
  have hGm : G.Monic := ((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C e)
  have hG : G.natDegree = 3 := by
    dsimp only [G]
    rw [((monic_X_sub_C a).mul (monic_X_sub_C b)).natDegree_mul (monic_X_sub_C e),
      (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
    simp
  have divA := sq_dvd_of_nonnegative_contact ha hn hSa
  have divB := sq_dvd_of_nonnegative_contact (ha.trans hab) hn hSb
  have divE := sq_dvd_of_nonnegative_contact (ha.trans (hab.trans hbe)) hn hSe
  have copAB := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab.ne).isUnit
  have copAE := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hab.trans hbe).ne).isUnit
  have copBE := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hbe.ne).isUnit
  have hdiv : G ^ 2 ∣ S := by
    simp only [G, mul_pow]
    exact (copAE.pow.mul_left copBE.pow).mul_dvd (copAB.pow.mul_dvd divA divB) divE
  obtain ⟨R, hR⟩ := hdiv
  have hRn : R ≠ 0 := by
    intro h
    rw [hR, h, mul_zero, eval_zero] at hpos
    exact (lt_irrefl 0 hpos)
  have hRd : R.natDegree = 0 := by
    rw [hR, natDegree_mul (pow_ne_zero _ hGm.ne_zero) hRn, natDegree_pow, hG] at hdeg
    omega
  let γ := R.coeff 0
  have hconst : R = C γ := eq_C_of_natDegree_eq_zero hRd
  have heval : S.eval 0 = γ * G.eval 0 ^ 2 := by
    rw [hR, hconst, eval_mul, eval_pow, eval_C, mul_comm]
  rw [heval] at hpos
  exact ⟨γ, pos_of_mul_pos_left hpos (sq_nonneg _), by rw [hR, hconst, mul_comm]⟩

end SPR.N7
