import SPR.General.FiniteContactMoment
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# A finite quadrature sign from a derivative chain

For a positive ordered support, generalized Rolle relates the highest
interpolation coefficient to a derivative at an interior point. The
formula applies to a supplied derivative chain on the positive half-line.
-/

namespace SPR.General

open Polynomial Set

noncomputable section

private theorem exists_ordered_rolle_zeros {m : ℕ} {f g : ℝ → ℝ}
    (hD : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x) {t : Fin (m + 1) → ℝ}
    (ht : StrictMono t) (ht₀ : ∀ i, 0 < t i) (hzero : ∀ i, f (t i) = 0) :
    ∃ u : Fin m → ℝ, StrictMono u ∧ (∀ i, 0 < u i) ∧ (∀ i, g (u i) = 0) := by
  have hstep (i : Fin m) : ∃ x ∈ Ioo (t i.castSucc) (t i.succ), g x = 0 := by
    apply exists_hasDerivAt_eq_zero (ht (Fin.castSucc_lt_succ))
    · intro y hy
      exact (hD y ((ht₀ _).trans_le hy.1)).continuousAt.continuousWithinAt
    · rw [hzero, hzero]
    · intro y hy
      exact hD y ((ht₀ _).trans hy.1)
  choose u hu hgz using hstep
  refine ⟨u, ?_, fun i ↦ (ht₀ _).trans (hu i).1, hgz⟩
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    change (i : ℕ) + 1 ≤ (j : ℕ)
    exact hij
  exact (hu i).2.trans_le ((ht.monotone hle).trans (hu j).1.le)

private theorem exists_top_derivative_zero {m : ℕ} {f : ℕ → ℝ → ℝ}
    (hD : ∀ k < m, ∀ x : ℝ, 0 < x → HasDerivAt (f k) (f (k + 1) x) x)
    {t : Fin (m + 1) → ℝ} (ht : StrictMono t) (ht₀ : ∀ i, 0 < t i)
    (hzero : ∀ i, f 0 (t i) = 0) :
    ∃ x : ℝ, 0 < x ∧ f m x = 0 := by
  induction m generalizing f with
  | zero =>
    exact ⟨t 0, ht₀ 0, hzero 0⟩
  | succ m ih =>
    obtain ⟨u, hu, hu₀, huZ⟩ :=
      exists_ordered_rolle_zeros (hD 0 (Nat.zero_lt_succ m)) ht ht₀ hzero
    let g (k : ℕ) := f (k + 1)
    have hg (k : ℕ) (hk : k < m) (x : ℝ) (hx : 0 < x) :
        HasDerivAt (g k) (g (k + 1) x) x :=
      hD (k + 1) (Nat.succ_lt_succ hk) x hx
    exact ih hg hu hu₀ huZ

/-- A divided difference on positive real nodes equals the top derivative
at some positive point divided by the factorial of the interpolation degree. -/
theorem exists_derivative_eq_contact_quadrature {m : ℕ} {f : ℕ → ℝ → ℝ}
    (hD : ∀ k < m, ∀ x : ℝ, 0 < x → HasDerivAt (f k) (f (k + 1) x) x)
    {t : Fin (m + 1) → ℝ} (ht : StrictMono t) (ht₀ : ∀ i, 0 < t i) :
    ∃ x : ℝ, 0 < x ∧
      f m x = (m.factorial : ℝ) * ∑ i, f 0 (t i) / nodeDenominator t i := by
  classical
  let p : ℝ[X] := Lagrange.interpolate Finset.univ t (fun i ↦ f 0 (t i))
  have hd : p.degree < (Finset.univ : Finset (Fin (m + 1))).card :=
    Lagrange.degree_interpolate_lt _ ht.injective.injOn
  have hnd : p.natDegree ≤ m := by
    by_cases hp : p = 0
    · simp [hp]
    have hcast : p.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using hd
    rw [degree_eq_natDegree hp] at hcast
    exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hcast)
  let g (k : ℕ) (x : ℝ) := f k x - (derivative^[k] p).eval x
  have hg (k : ℕ) (hk : k < m) (x : ℝ) (hx : 0 < x) :
      HasDerivAt (g k) (g (k + 1) x) x := by
    have h := (hD k hk x hx).sub ((derivative^[k] p).hasDerivAt x)
    simpa only [g, Function.iterate_succ_apply'] using h
  have hz (i : Fin (m + 1)) : g 0 (t i) = 0 := by
    change f 0 (t i) - p.eval (t i) = 0
    rw [sub_eq_zero]
    exact (Lagrange.eval_interpolate_at_node (fun i ↦ f 0 (t i))
      ht.injective.injOn (Finset.mem_univ i)).symm
  obtain ⟨x, hx, hgz⟩ := exists_top_derivative_zero hg ht ht₀ hz
  refine ⟨x, hx, ?_⟩
  have htop : (derivative^[m] p).natDegree = 0 := by
    exact Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p m).trans_eq
      (Nat.sub_eq_zero_of_le hnd))
  have hcoeff : p.coeff m = ∑ i, f 0 (t i) / nodeDenominator t i := by
    have h := Lagrange.coeff_eq_sum ht.injective.injOn hd
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
      nodeDenominator, p, Lagrange.eval_interpolate_at_node _ ht.injective.injOn
        (Finset.mem_univ _)] using h
  change f m x - (derivative^[m] p).eval x = 0 at hgz
  rw [sub_eq_zero, eq_C_of_natDegree_eq_zero htop, eval_C, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul, hcoeff] at hgz
  exact hgz

/-- A nonpositive top derivative gives a nonpositive divided difference
on any strictly ordered positive support of the appropriate size. -/
theorem contact_quadrature_nonpos {m : ℕ} {f : ℕ → ℝ → ℝ}
    (hD : ∀ k < m, ∀ x : ℝ, 0 < x → HasDerivAt (f k) (f (k + 1) x) x)
    (h : ∀ x : ℝ, 0 < x → f m x ≤ 0) {t : Fin (m + 1) → ℝ}
    (ht : StrictMono t) (ht₀ : ∀ i, 0 < t i) :
    ∑ i, f 0 (t i) / nodeDenominator t i ≤ 0 := by
  obtain ⟨x, hx, hq⟩ := exists_derivative_eq_contact_quadrature hD ht ht₀
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  exact nonpos_of_mul_nonpos_right (hq ▸ h x hx) hm

end

end SPR.General
