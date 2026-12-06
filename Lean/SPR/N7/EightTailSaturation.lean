import SPR.General.PairingContacts
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Order.Interval.Set.Infinite

/-!
# The three-contact lower spectrum of degree seven

Three distinct positive contacts use six degrees. With positive value
at zero and leading coefficient one, the seventh factor is monic
linear with its root strictly negative.
-/

namespace SPR.N7

open Polynomial SPR.General Filter
open scoped Topology

noncomputable section

/-- A monic degree-seven weak spectrum with three positive contacts
and positive constant term has exactly the prescribed squared factors
and one negative residual root. -/
theorem eightTail_three_contact_factor {S : ℝ[X]} (hm : S.Monic) (hdeg : S.natDegree = 7)
    (hpos : 0 < S.eval 0) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ S.eval x)
    {a f s : ℝ} (ha : 0 < a) (haf : a < f) (hfs : f < s)
    (hSa : S.eval a = 0) (hSf : S.eval f = 0) (hSs : S.eval s = 0) :
    ∃ r : ℝ, r < 0 ∧ ∀ x : ℝ, S.eval x = (x - r) * (x - a) ^ 2 * (x - f) ^ 2 * (x - s) ^ 2 := by
  let G : ℝ[X] := (X - C a) * (X - C f) * (X - C s)
  have hGm : G.Monic := ((monic_X_sub_C a).mul (monic_X_sub_C f)).mul (monic_X_sub_C s)
  have hG : G.natDegree = 3 := by
    dsimp only [G]
    rw [((monic_X_sub_C a).mul (monic_X_sub_C f)).natDegree_mul (monic_X_sub_C s),
      (monic_X_sub_C a).natDegree_mul (monic_X_sub_C f)]
    simp
  have divA := sq_dvd_of_nonnegative_contact ha hn hSa
  have divF := sq_dvd_of_nonnegative_contact (ha.trans haf) hn hSf
  have divS := sq_dvd_of_nonnegative_contact (ha.trans (haf.trans hfs)) hn hSs
  have copAF := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr haf.ne).isUnit
  have copAS := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (haf.trans hfs).ne).isUnit
  have copFS := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hfs.ne).isUnit
  have hdiv : G ^ 2 ∣ S := by
    dsimp only [G]
    simp only [mul_pow]
    exact (copAS.pow.mul_left copFS.pow).mul_dvd (copAF.pow.mul_dvd divA divF) divS
  obtain ⟨R, hR⟩ := hdiv
  have hR₀ : R ≠ 0 := by intro he; exact hm.ne_zero (by simp [hR, he])
  have hRd : R.natDegree = 1 := by
    rw [hR, natDegree_mul (pow_ne_zero _ hGm.ne_zero) hR₀, natDegree_pow, hG] at hdeg
    omega
  have hRm : R.Monic := by
    unfold Monic at hm ⊢
    simpa only [hR, leadingCoeff_mul, (hGm.pow 2).leadingCoeff, one_mul] using hm
  let β := R.coeff 0
  have hRform : R = X + C β := hRm.eq_X_add_C hRd
  have heval (x : ℝ) : S.eval x = (x + β) * (x - a) ^ 2 * (x - f) ^ 2 * (x - s) ^ 2 := by
    simp only [hR, hRform, G, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add, mul_pow]
    ac_rfl
  have hβ : 0 < β := by
    rw [heval 0, zero_add] at hpos
    exact pos_of_mul_pos_left (pos_of_mul_pos_left (pos_of_mul_pos_left hpos (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)
  exact ⟨-β, neg_lt_zero.mpr hβ, fun x ↦ by simpa only [sub_neg_eq_add] using heval x⟩

/-- Dividing a weak spectrum by its two double contact factors preserves
the leading coefficient, positivity at zero and nonnegativity on the closed
positive axis. The actual degree decreases by four. -/
theorem weak_spectrum_two_contact_residual {S : ℝ[X]}
    (hpos : 0 < S.eval 0) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ S.eval x)
    {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hSb : S.eval b = 0) (hSc : S.eval c = 0) :
    ∃ R : ℝ[X], R.leadingCoeff = S.leadingCoeff ∧ R.natDegree + 4 = S.natDegree ∧ 0 < R.eval 0 ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x) ∧ S = ((X - C b) * (X - C c)) ^ 2 * R := by
  let G : ℝ[X] := (X - C b) * (X - C c)
  have hc := hb.trans hbc
  have hGm : G.Monic := (monic_X_sub_C b).mul (monic_X_sub_C c)
  have hG : G.natDegree = 2 := by
    dsimp only [G]
    rw [(monic_X_sub_C b).natDegree_mul (monic_X_sub_C c)]
    simp
  have cop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hbc.ne).isUnit
  have hdvd : G ^ 2 ∣ S := by
    simpa only [G, mul_pow] using
      cop.pow.mul_dvd (sq_dvd_of_nonnegative_contact hb hn hSb)
        (sq_dvd_of_nonnegative_contact hc hn hSc)
  obtain ⟨R, hR⟩ := hdvd
  have hR₀ : R ≠ 0 := by
    intro he
    simp [hR, he] at hpos
  have hRd : R.natDegree + 4 = S.natDegree := by
    conv_rhs => rw [hR]
    rw [natDegree_mul (pow_ne_zero _ hGm.ne_zero) hR₀, natDegree_pow, hG]
    omega
  have hRl : R.leadingCoeff = S.leadingCoeff := by
    conv_rhs => rw [hR]
    rw [leadingCoeff_mul, (hGm.pow 2).leadingCoeff, one_mul]
  have heval (x : ℝ) : S.eval x = ((x - b) * (x - c)) ^ 2 * R.eval x := by
    simp only [hR, G, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have hrpos : 0 < R.eval 0 := by
    rw [heval 0] at hpos
    exact pos_of_mul_pos_right hpos (sq_nonneg _)
  refine ⟨R, hRl, hRd, hrpos, ?_, hR⟩
  intro x hx
  by_contra! hneg
  have nearby : ∀ᶠ y in 𝓝 x, R.eval y < 0 :=
    R.continuous.continuousAt.eventually_lt continuousAt_const hneg
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp nearby
  have hI : (Set.Ioo x (x + ε)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨y, ⟨hxy, hyε⟩, hy⟩ := hI.exists_notMem_finset {b, c}
  have hybc : y ≠ b ∧ y ≠ c := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hy
  have hydist : dist y x < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
    linarith
  have hnry := hnear hydist
  have hsy := hn y (hx.trans hxy.le)
  rw [heval y] at hsy
  exact hsy.not_gt (mul_neg_of_pos_of_neg
    (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hybc.1) (sub_ne_zero.mpr hybc.2))) hnry)

/-- Two positive contacts of a monic degree-seven weak spectrum leave a
monic cubic residual, still nonnegative on the closed positive axis. -/
theorem eightTail_two_contact_residual {S : ℝ[X]} (hm : S.Monic) (hdeg : S.natDegree = 7)
    (hpos : 0 < S.eval 0) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ S.eval x)
    {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hSb : S.eval b = 0) (hSc : S.eval c = 0) :
    ∃ R : ℝ[X], R.Monic ∧ R.natDegree = 3 ∧ 0 < R.eval 0 ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x) ∧ S = ((X - C b) * (X - C c)) ^ 2 * R := by
  obtain ⟨R, hRl, hRd, hRpos, hRn, hR⟩ :=
    weak_spectrum_two_contact_residual hpos hn hb hbc hSb hSc
  exact ⟨R, hRl.trans hm.leadingCoeff, by omega, hRpos, hRn, hR⟩

end

end SPR.N7
