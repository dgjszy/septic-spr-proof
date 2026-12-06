import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin

/-!
# Finite scalar zero moments and their signs

For (k+2) distinct real nodes, annihilation of all polynomials of degree
at most (k) fixes the weights up to one nonzero common multiple.
On a strictly ordered support the normalized signs alternate.
-/

namespace SPR.General

open Polynomial

noncomputable section

/-- The denominator of the Lagrange coefficient at a node. -/
def nodeDenominator {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (v i - v j)

theorem nodeDenominator_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    (i : Fin m) : nodeDenominator v i ≠ 0 := by
  unfold nodeDenominator
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (fun he ↦ (Finset.mem_erase.mp hj).1 (hv he).symm)

/-- The Lagrange coefficient weights annihilate every polynomial of degree
at most (k) on (k+2) distinct nodes. -/
theorem sum_eval_div_nodeDenominator {k : ℕ} {v : Fin (k + 2) → ℝ}
    (hv : Function.Injective v) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    ∑ i, p.eval (v i) / nodeDenominator v i = 0 := by
  classical
  have hd : p.degree < (Finset.univ : Finset (Fin (k + 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < k + 2 by omega))
  have h := Lagrange.coeff_eq_sum hv.injOn hd
  rw [Finset.card_univ, Fintype.card_fin,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2 - 1)] at h
  exact h.symm

/-- An annihilating vector multiplied coordinatewise by the corresponding
Lagrange denominators is constant. -/
theorem zero_moment_mul_nodeDenominator {k : ℕ} {v μ : Fin (k + 2) → ℝ}
    (hμ : ∀ p : ℝ[X], p.natDegree ≤ k → ∑ i, μ i * p.eval (v i) = 0)
    (i j : Fin (k + 2)) :
    μ i * nodeDenominator v i = μ j * nodeDenominator v j := by
  classical
  by_cases hij : i = j
  · simp [hij]
  have hji : j ≠ i := fun h ↦ hij h.symm
  let s := ((Finset.univ : Finset (Fin (k + 2))).erase i).erase j
  have hj_mem : j ∈ (Finset.univ : Finset (Fin (k + 2))).erase i :=
    Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hi_mem : i ∈ (Finset.univ : Finset (Fin (k + 2))).erase j :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  have hj_s : j ∉ s := Finset.notMem_erase _ _
  let p : ℝ[X] := ∏ z ∈ s, (X - C (v z))
  have hp : p.natDegree ≤ k := by
    dsimp [p]
    rw [natDegree_prod_of_monic (s := s) (f := fun z ↦ X - C (v z))
      (fun z _ ↦ monic_X_sub_C (v z))]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    dsimp only [s]
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have heval (z : Fin (k + 2)) :
      p.eval (v z) = ∏ q ∈ s, (v z - v q) := by
    simp [p, eval_prod]
  have hvanish : ∑ z ∈ s, μ z * p.eval (v z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have h := Finset.prod_eq_zero (f := fun q ↦ v z - v q) hz (sub_self (v z))
    rw [heval, h, mul_zero]
  have hz := hμ p hp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ hj_mem, hvanish, add_zero] at hz
  have hdi : nodeDenominator v i = (v i - v j) * p.eval (v i) := by
    unfold nodeDenominator
    rw [← Finset.insert_erase hj_mem, Finset.prod_insert hj_s, heval]
  have hdj : nodeDenominator v j = (v j - v i) * p.eval (v j) := by
    unfold nodeDenominator
    rw [← Finset.insert_erase hi_mem, Finset.prod_insert, heval]
    · dsimp only [s]
      rw [Finset.erase_right_comm]
    · exact Finset.notMem_erase _ _
  rw [hdi, hdj]
  linear_combination (v i - v j) * hz

/-- The sign of the denominator on a strictly increasing finite support
is the parity of the number of nodes lying to its right. -/
theorem signed_nodeDenominator_pos {m : ℕ} {v : Fin m → ℝ} (hv : StrictMono v) (i : Fin m) :
    0 < (-1 : ℝ) ^ (m - 1 - (i : ℕ)) * nodeDenominator v i := by
  classical
  let s := (Finset.univ : Finset (Fin m)).erase i
  let sign (j : Fin m) : ℝ := if i < j then -1 else 1
  have hsign : ∏ j ∈ s, sign j = (-1 : ℝ) ^ (m - 1 - (i : ℕ)) := by
    have hset : s.filter (fun j ↦ i < j) = Finset.Ioi i := by
      ext j
      simp only [s, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
    simp [sign, Finset.prod_ite, hset, Fin.card_Ioi]
  rw [← hsign, nodeDenominator, ← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
  · simp only [sign, if_neg h.not_gt, one_mul]
    exact sub_pos.mpr (hv h)
  · simp only [sign, if_pos h, neg_one_mul]
    exact neg_pos.mpr (sub_neg.mpr (hv h))

end

end SPR.General
