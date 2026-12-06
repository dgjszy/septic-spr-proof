import SPR.N7.ScalarContactMoments
import SPR.General.FiniteContactMoment

/-!
# Ordered scalar contact rows and reconstruction of their dependence

The signed Lagrange denominators determine the orientation of the
ordered actual contact rows. Conversely their sign pattern suffices
to construct a positive dependence of all eight original coefficients.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- An actual box member and a compactified coordinate, with an exact scalar
interpretation of its cleared row for every test numerator. -/
structure PhysicalContactRow (K : Box 7) (b : ℝ[X]) where
  denominator : ℝ[X]
  coordinate : ℝ
  factor : ℝ
  member : K.Contains denominator
  coordinate_mem : coordinate ∈ Icc 0 1
  nonzero : factor ≠ 0
  pairing : ∀ f : RowSpace 7, rowDot (compactRow denominator coordinate) f =
    factor * compactScalarEval 6 (contactDeterminant b (numeratorPoly f)) coordinate

/-- The scalar identity for a contact row in particular vanishes at the
reference numerator itself. -/
theorem PhysicalContactRow.reference_pairing_zero {K : Box 7} {b : RowSpace 7}
    (r : PhysicalContactRow K (numeratorPoly b)) :
    rowDot (compactRow r.denominator r.coordinate) b = 0 := by
  rw [r.pairing, contactDeterminant, mul_comm (oddAxis _) (evenAxis _), sub_self]
  simp [compactScalarEval]

/-- At a zero endpoint the weak reference has zero constant coefficient. -/
theorem PhysicalContactRow.reference_coeff_zero {K : Box 7} {b : RowSpace 7}
    (r : PhysicalContactRow K (numeratorPoly b)) (hs : K.Stable) (hu : r.coordinate = 0) :
    (numeratorPoly b).coeff 0 = 0 := by
  have hh := r.reference_pairing_zero
  rw [hu, rowDot_compactRow_zero] at hh
  have ha₀ : 0 < r.denominator.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs _ r.member) (by rw [r.member.1.leadingCoeff]; norm_num)
      0 (Nat.zero_le _)
  rw [show (numeratorPoly b).coeff 0 = b 0 from coeff_numeratorPoly b 0]
  exact (mul_eq_zero.mp hh).resolve_right ha₀.ne'

/-- At an infinite endpoint the weak reference has zero degree-seven coefficient. -/
theorem PhysicalContactRow.reference_coeff_seven {K : Box 7} {b : RowSpace 7}
    (r : PhysicalContactRow K (numeratorPoly b)) (hu : r.coordinate = 1) :
    (numeratorPoly b).coeff 7 = 0 := by
  have hh := r.reference_pairing_zero
  have ha₇ : r.denominator.coeff 7 = 1 := by
    calc
      _ = r.denominator.coeff r.denominator.natDegree :=
        congrArg r.denominator.coeff r.member.2.1.symm
      _ = 1 := r.member.1.coeff_natDegree
  rw [hu, rowDot_compactRow_one r.member.2.1.le, ha₇, mul_one] at hh
  exact (coeff_numeratorPoly b (Fin.last 7)).trans hh

/-- In increasing order, the factors of the actual certificate alternate
with one common orientation. The physical endpoint factors retain their
fixed signs. -/
theorem exists_ordered_physical_contactRows {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    ∃ (r : Fin 8 → PhysicalContactRow K (numeratorPoly D.weak)) (orientation : ℝ),
      StrictMono (fun i ↦ (r i).coordinate) ∧
      (∀ (i : Fin 8), 0 < orientation * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (r i).factor)) ∧
      (∀ i, (r i).coordinate = 0 → (r i).factor < 0) ∧
      (∀ i, (r i).coordinate = 1 → 0 < (r i).factor) := by
  classical
  obtain ⟨S⟩ := exists_scalarContactData hs hf D
  obtain ⟨e', he'⟩ := contact_coordinates_sorted hs hf D
  let e : Fin 8 ≃ Fin D.count := (finCongr (contact_count_eq_eight hs hf D).symm).trans e'
  let r (i : Fin 8) : PhysicalContactRow K (numeratorPoly D.weak) :=
    ⟨D.denominator (e i), D.coordinate (e i), S.factor (e i), D.member (e i),
      D.coordinate_mem (e i), S.nonzero (e i), S.pairing (e i)⟩
  let u : Fin 8 → ℝ := fun i ↦ (r i).coordinate
  let μ (i : Fin 8) : ℝ := D.weight (e i) * (r i).factor
  have hu : StrictMono u := by
    intro i j hij
    exact he' (show ((finCongr (contact_count_eq_eight hs hf D).symm) i) <
        ((finCongr (contact_count_eq_eight hs hf D).symm) j) from hij)
  have hm (p : ℝ[X]) (hp : p.natDegree ≤ 6) :
      ∑ i, μ i * p.eval (u i) = 0 := by
    rw [show (∑ i, μ i * p.eval (u i)) =
      ∑ j, D.weight j * S.factor j * p.eval (D.coordinate j) from
        Equiv.sum_comp e (fun j ↦ D.weight j * S.factor j * p.eval (D.coordinate j))]
    exact S.zero_moment hs hf hp
  let orientation := μ 7 * nodeDenominator u 7
  refine ⟨r, orientation, hu, ?_, ?_, ?_⟩
  · intro i
    have hh : μ i * nodeDenominator u i = orientation :=
      zero_moment_mul_nodeDenominator (k := 6) hm i 7
    rw [← hh]
    calc
      _ = (D.weight (e i) * (r i).factor ^ 2) *
          ((-1 : ℝ) ^ (7 - (i : ℕ)) * nodeDenominator u i) := by
        dsimp [μ]
        ring
      _ > 0 := mul_pos (mul_pos (D.weight_pos (e i)) (sq_pos_of_ne_zero (r i).nonzero))
        (signed_nodeDenominator_pos hu i)
  · exact fun i ↦ S.negative_at_zero (e i)
  · exact fun i ↦ S.positive_at_one (e i)

/-- Eight increasing physical rows with one alternating orientation admit
positive weights cancelling the full original coefficient vector. -/
theorem exists_positive_rowWeights_of_orientation {K : Box 7} {b : ℝ[X]}
    (r : Fin 8 → PhysicalContactRow K b) (hu : StrictMono (fun i ↦ (r i).coordinate))
    {orientation : ℝ}
    (hs : ∀ (i : Fin 8), 0 < orientation * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (r i).factor)) :
    ∃ w : Fin 8 → ℝ, (∀ i, 0 < w i) ∧
      ∑ i, w i • compactRow (n := 7) (r i).denominator (r i).coordinate = 0 := by
  classical
  let u : Fin 8 → ℝ := fun i ↦ (r i).coordinate
  let w (i : Fin 8) : ℝ := orientation / ((r i).factor * nodeDenominator u i)
  have hd (i : Fin 8) : nodeDenominator u i ≠ 0 := nodeDenominator_ne_zero hu.injective i
  have hw (i : Fin 8) : 0 < w i := by
    have hsign := signed_nodeDenominator_pos hu i
    have hprod := mul_pos (hs i) hsign
    have hneg : ((-1 : ℝ) ^ (7 - (i : ℕ))) * (-1) ^ (7 - (i : ℕ)) = 1 := by
      rw [← mul_pow]
      norm_num
    have hp : 0 < orientation * ((r i).factor * nodeDenominator u i) := by
      have he : (orientation * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (r i).factor)) *
          (((-1 : ℝ) ^ (7 - (i : ℕ))) * nodeDenominator u i) =
          orientation * ((r i).factor * nodeDenominator u i) := by
        calc
          _ = ((-1 : ℝ) ^ (7 - (i : ℕ)) * (-1) ^ (7 - (i : ℕ))) *
              (orientation * ((r i).factor * nodeDenominator u i)) := by ring
          _ = _ := by rw [hneg, one_mul]
      exact he ▸ hprod
    change 0 < orientation / ((r i).factor * nodeDenominator u i)
    rw [div_eq_mul_inv]
    rcases mul_pos_iff.mp hp with h | h
    · exact mul_pos h.1 (inv_pos.mpr h.2)
    · exact mul_pos_of_neg_of_neg h.1 (inv_lt_zero.mpr h.2)
  refine ⟨w, hw, ?_⟩
  have hsum (f : RowSpace 7) :
      ∑ i, w i * rowDot (compactRow (r i).denominator (r i).coordinate) f = 0 := by
    let p := compactScalarPolynomial 6 (contactDeterminant b (numeratorPoly f))
    have hp := compactScalarPolynomial_degree_le 6 (contactDeterminant b (numeratorPoly f))
    calc
      _ = ∑ i, orientation * (p.eval (u i) / nodeDenominator u i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(r i).pairing]
        dsimp [w, p, u]
        rw [eval_compactScalarPolynomial]
        field_simp [(r i).nonzero, hd i]
      _ = 0 := by
        rw [← Finset.mul_sum, sum_eval_div_nodeDenominator (k := 6) hu.injective hp, mul_zero]
  funext j
  have hj := hsum (Pi.single j 1)
  simpa [rowDot, Pi.single_apply, Finset.sum_apply] using hj

end

end SPR.N7
