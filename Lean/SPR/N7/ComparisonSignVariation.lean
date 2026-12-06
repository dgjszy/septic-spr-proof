import SPR.N7.ComparisonAxes

/-!
# Sign changes and endpoint degree allowances

Each strict change across consecutive positive events consumes a distinct
positive root. A root at the physical origin consumes a further degree,
even though that origin is not a positive event.
-/

namespace SPR.N7

open Polynomial Set

noncomputable section

private theorem roots_between_sign_changes {n : ℕ} {p : ℝ[X]} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x)
    (hsgn : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧
      ∀ i, r i ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.eval (r i) = 0 := by
  have ht (i : Fin n) : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
  choose r hr hr₀ using fun i ↦ exists_root_between (ht i) (hsgn i)
  refine ⟨r, ?_, fun i ↦ ⟨hr i, hr₀ i⟩⟩
  intro i j hij
  have hstep : i.succ ≤ j.castSucc := by
    change (i : ℕ) + 1 ≤ (j : ℕ)
    exact Nat.succ_le_of_lt hij
  exact (hr i).2.trans_le ((hx.monotone hstep).trans (hr j).1.le)

/-- A finite set of distinct real zeros has cardinality at most the degree
of a nonzero polynomial. -/
theorem card_simple_roots_le_degree {p : ℝ[X]} (hp : p ≠ 0)
    (s : Finset ℝ) (hs : ∀ x ∈ s, p.eval x = 0) : s.card ≤ p.natDegree := by
  have hsub : s ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hs x hx))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))

/-- The degree bounds the number of successive strict sign changes. -/
theorem sign_changes_le_degree {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x)
    (hsgn : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    n ≤ p.natDegree := by
  classical
  obtain ⟨r, hr, hroot⟩ := roots_between_sign_changes hx hsgn
  have hcard : (Finset.univ.image r).card = n := by
    rw [Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply card_simple_roots_le_degree hp
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact (hroot i).2

/-- If the origin is a root, positive events can use at most the remaining
degree. This includes comparison polynomials that vanish at the origin. -/
theorem sign_changes_add_one_le_degree_of_origin_root {n : ℕ} {p : ℝ[X]}
    (hp : p ≠ 0) (hzero : p.eval 0 = 0) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (hx₀ : 0 < x 0)
    (hsgn : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    n + 1 ≤ p.natDegree := by
  classical
  obtain ⟨r, hr, hroot⟩ := roots_between_sign_changes hx hsgn
  let s := Finset.univ.image r
  have hs₀ : (0 : ℝ) ∉ s := by
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    have hpos : 0 < r i :=
      hx₀.trans_le ((hx.monotone (Fin.zero_le i.castSucc)).trans (hroot i).1.1.le)
    exact hpos.ne' hi
  have hcard : (insert 0 s).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hs₀]
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply card_simple_roots_le_degree hp
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hzero
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hroot i).2

end

end SPR.N7
