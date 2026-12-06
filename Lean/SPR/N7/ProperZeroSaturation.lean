import SPR.General.PairingContacts

/-!
# Complete factorization at two saturated contacts

A nonzero degree-at-most-five spectrum with two positive contacts
is a product of their two squared factors and a nonzero nonnegative
affine residual. The residual may have degree zero.
-/

namespace SPR.N7

open Polynomial SPR.General

noncomputable section

/-- Exact affine residual at two distinct positive contacts. -/
theorem exists_affine_residual_of_two_contacts {p : ℝ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ 5) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (hpu : p.eval u = 0) (hpv : p.eval v = 0) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      p = (C α * X + C β) * ((X - C u) * (X - C v)) ^ 2 := by
  let G : ℝ[X] := (X - C u) * (X - C v)
  have hm : G.Monic := (monic_X_sub_C u).mul (monic_X_sub_C v)
  have hG : G.natDegree = 2 := by
    dsimp only [G]
    rw [natDegree_mul (monic_X_sub_C u).ne_zero (monic_X_sub_C v).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr huv).isUnit
  have hdiv : G ^ 2 ∣ p := by
    dsimp only [G]
    rw [mul_pow]
    exact hcop.pow.mul_dvd (sq_dvd_of_nonnegative_contact hu hn hpu)
      (sq_dvd_of_nonnegative_contact hv hn hpv)
  obtain ⟨r, hr⟩ := hdiv
  have hr₀ : r ≠ 0 := by intro hh; simp [hr, hh] at hp
  have hrd : r.natDegree ≤ 1 := by
    rw [hr, natDegree_mul (pow_ne_zero _ hm.ne_zero) hr₀, natDegree_pow, hG] at hdeg
    omega
  have heval (x : ℝ) : p.eval x = ((x - u) * (x - v)) ^ 2 * r.eval x := by
    simp only [hr, G, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have hnr (x : ℝ) (hx : 0 ≤ x) (hxu : x ≠ u) (hxv : x ≠ v) : 0 ≤ r.eval x := by
    have hh := hn x hx
    rw [heval] at hh
    exact nonneg_of_mul_nonneg_right hh
      (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxu) (sub_ne_zero.mpr hxv)))
  let α := r.coeff 1
  let β := r.coeff 0
  have hrform : r = C α * X + C β := by
    calc
      r = C (r.coeff 0) * X ^ 0 + C (r.coeff 1) * X ^ 1 := by
        conv_lhs => rw [r.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
      _ = _ := by simp [α, β, add_comm]
  have hrEval (x : ℝ) : r.eval x = α * x + β := by
    rw [hrform]
    simp
  have hβ : 0 ≤ β := by
    have h := hnr 0 le_rfl hu.ne hv.ne
    simpa only [hrEval, mul_zero, zero_add] using h
  have hα : 0 ≤ α := by
    by_contra! hh
    let x := max (max u v) (β / (-α)) + 1
    have hxu : u < x := by
      have h := (le_max_left u v).trans (le_max_left (max u v) (β / (-α)))
      dsimp only [x]
      linarith
    have hxv : v < x := by
      have h := (le_max_right u v).trans (le_max_left (max u v) (β / (-α)))
      dsimp only [x]
      linarith
    have hxα : β / (-α) < x := by
      have h := le_max_right (max u v) (β / (-α))
      dsimp only [x]
      linarith
    have hnrx := hnr x (hu.le.trans hxu.le) hxu.ne' hxv.ne'
    rw [hrEval] at hnrx
    have hxβ := (div_lt_iff₀ (neg_pos.mpr hh)).mp hxα
    linarith
  have hsum : 0 < α + β := by
    by_contra! hh
    have ha : α = 0 := by linarith
    have hb : β = 0 := by linarith
    exact hr₀ (by simp only [hrform, ha, hb, map_zero, zero_mul, add_zero])
  exact ⟨α, β, hα, hβ, hsum, by rw [hr, hrform, mul_comm]⟩

end

end SPR.N7
