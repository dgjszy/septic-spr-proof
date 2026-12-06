import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Compact convex hulls and positive representations of rows

Carathéodory's theorem reduces the hull of a compact subset in finite
dimension to finitely many continuous images of compact simplices and
tuples of points. The same representation gives strictly positive
weights and affine independence for a selected contact set.
-/

namespace SPR.General

open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A convex-hull point has a positive representation by an affinely independent
finite list of points from the original set. -/
theorem convexHull_positive_fin {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ k : ℕ, k ≤ Module.finrank ℝ E + 1 ∧
      ∃ (p : Fin k → E) (w : Fin k → ℝ),
        (∀ i, p i ∈ s) ∧ AffineIndependent ℝ p ∧ (∀ i, 0 < w i) ∧
        (∑ i, w i) = 1 ∧ (∑ i, w i • p i) = x := by
  obtain ⟨ι, inst, z, w, hz, hi, hp, hw, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype ι := inst
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1),
    z ∘ e.symm, w ∘ e.symm, fun i ↦ hz ⟨e.symm i, rfl⟩,
    hi.comp_embedding e.symm.toEmbedding, fun i ↦ hp (e.symm i), ?_, ?_⟩
  · exact (Equiv.sum_comp e.symm w).trans hw
  · exact (Equiv.sum_comp e.symm fun i ↦ w i • z i).trans hx

private def combinations (s : Set E) (k : ℕ) : Set E :=
  (fun x : (Fin k → ℝ) × (Fin k → E) ↦ ∑ i, x.1 i • x.2 i) ''
    (stdSimplex ℝ (Fin k) ×ˢ Set.pi univ fun _ ↦ s)

private theorem isCompact_combinations {s : Set E} (hs : IsCompact s) (k : ℕ) :
    IsCompact (combinations s k) := by
  have hc : IsCompact (Set.pi (univ : Set (Fin k)) fun _ ↦ s) :=
    isCompact_univ_pi fun _ ↦ hs
  apply ((isCompact_stdSimplex ℝ (Fin k)).prod hc).image
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((continuous_apply i).comp continuous_fst).smul
    ((continuous_apply i).comp continuous_snd)

/-- In finite dimension the ordinary convex hull of a compact set is compact. -/
theorem isCompact_convexHull_of_isCompact {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s = ⋃ k : Fin (Module.finrank ℝ E + 2), combinations s k := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, p, w, hp, _, hw, hsum, hx⟩ := convexHull_positive_fin hx
      refine mem_iUnion.mpr ⟨⟨k, by omega⟩, ?_⟩
      exact ⟨(w,p), ⟨⟨fun i ↦ (hw i).le, hsum⟩, fun i _ ↦ hp i⟩, hx⟩
    · intro hx
      obtain ⟨k, ⟨⟨w,p⟩, ⟨hw,hp⟩, rfl⟩⟩ := mem_iUnion.mp hx
      exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ hw.1 i) hw.2
        (fun i _ ↦ subset_convexHull ℝ s (hp i (mem_univ _)))
  rw [he]
  exact isCompact_iUnion fun k ↦ isCompact_combinations hs k

/-- A nonnegative functional restricts every positive zero representation to
its kernel. Carathéodory's bound then uses the dimension of that kernel. -/
theorem convexHull_zero_contacts {s : Set E} (hzero : (0:E) ∈ convexHull ℝ s)
    (f : E →ₗ[ℝ] ℝ) (hn : ∀ x ∈ s, 0 ≤ f x) :
    ∃ k : ℕ, k ≤ Module.finrank ℝ f.ker + 1 ∧
      ∃ (z : Fin k → E) (w : Fin k → ℝ),
        (∀ i, z i ∈ s ∧ f (z i) = 0 ∧ 0 < w i) ∧ AffineIndependent ℝ z ∧
        (∑ i, w i) = 1 ∧ (∑ i, w i • z i) = 0 := by
  obtain ⟨k,_,z,w,hz,hi,hw,hws,hwz⟩ := convexHull_positive_fin hzero
  have he : ∑ i, w i * f (z i) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg f hwz
  have hf (i : Fin k) : f (z i) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hw j).le (hn (z j) (hz j)))).1 he i (Finset.mem_univ _)
    exact (mul_eq_zero.mp h).resolve_left (hw i).ne'
  let P (i : Fin k) : f.ker := ⟨z i, LinearMap.mem_ker.mpr (hf i)⟩
  have hP : AffineIndependent ℝ P := by
    exact AffineIndependent.of_comp f.ker.subtype.toAffineMap hi
  have hk := hP.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨k,by simpa using hk,z,w,fun i ↦ ⟨hz i,hf i,hw i⟩,hi,hws,hwz⟩

end

end SPR.General
