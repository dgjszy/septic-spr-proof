import SPR.N7.EndpointParityRealization
import SPR.N7.DirectEvenReplacement

/-!
# Preserving the complete physical row certificate under new widths

Every replacement member can depend on its test frequency.
The same eight-column weighted identity still holds for every
candidate numerator because both parity readings are preserved.
-/

namespace SPR.N7

open Polynomial Finset Set SPR.General
open SPR.General.RadiusBound (evenAxis oddAxis pairing_axes)

noncomputable section

/-- Realizing all original finite contact values in a stable
septic box transfers the same obstruction to a strict numerator. -/
theorem FiniteContactWitness.noSPR_of_finite_replay {K J : Box 7} {b : ℝ[X]}
    (T : FiniteContactWitness K b) (hs : J.Stable) (hne : (finiteContactIndices b).Nonempty)
    (hreplay : ∀ i ∈ finiteContactIndices b, ∃ a, J.Contains a ∧
      (evenAxis a).eval (T.frequency i ^ 2) =
        (evenAxis (T.denominator i)).eval (T.frequency i ^ 2) ∧
      (oddAxis a).eval (T.frequency i ^ 2) =
        (oddAxis (T.denominator i)).eval (T.frequency i ^ 2)) :
    ¬ J.HasSPR := by
  intro h
  obtain ⟨f, hf⟩ := J.strictRows_of_hasSPR hs h
  let a := monicPoly J.lower
  have ha : J.Contains a := J.contains_monicPoly _ (fun j ↦ ⟨le_rfl, J.ordered j⟩)
  have ha₀ : 0 < a.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs a ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  have hf₀ := hf _ (J.compactRow_mem ha (u := 0) ⟨le_rfl, zero_le_one⟩)
  rw [rowDot_compactRow_zero] at hf₀
  have hf₀' : 0 < f 0 := pos_of_mul_pos_left hf₀ ha₀.le
  have hf₇ := hf _ (J.compactRow_mem ha (u := 1) ⟨zero_le_one, le_rfl⟩)
  have ha₇ : a.coeff 7 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
  rw [rowDot_compactRow_one ha.2.1.le, ha₇, mul_one] at hf₇
  have hpair (i : Fin 8) (hi : i ∈ finiteContactIndices b) :
      0 < Segment.pairing (T.denominator i) (numeratorPoly f) (T.frequency i) := by
    obtain ⟨A, hA, hE, hO⟩ := hreplay i hi
    let w := T.frequency i
    have hw : 0 < 1 + w ^ 2 := by positivity
    have hmem : w ^ 2 / (1 + w ^ 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sq_nonneg w) hw.le, (div_le_one hw).mpr (by linarith)⟩
    have hp := hf _ (J.compactRow_mem hA hmem)
    rw [rowDot_at_frequency hA.2.1.le] at hp
    have hp' := (div_pos_iff_of_pos_right (pow_pos hw 7)).mp hp
    rw [pairing_axes, hE, hO] at hp'
    rw [pairing_axes]
    exact hp'
  have hsum := sum_pos (fun i hi ↦ mul_pos (T.physical i hi).2.1 (hpair i hi)) hne
  rw [T.moment f] at hsum
  exact hsum.not_ge (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr T.zeroMass_nonneg) hf₀'.le).trans
      (mul_nonneg T.topMass_nonneg hf₇.le)))

/-- Moving the lower even endpoint down at each actual test
reading suffices to replay the whole row certificate. -/
theorem FiniteContactWitness.noSPR_of_even_width_replay {K : Box 7} {b : ℝ[X]}
    (T : FiniteContactWitness K b) {W : ℝ[X]} (hW : ∀ i, 0 ≤ W.coeff i)
    (hdeg : W.natDegree ≤ 3) (hs : (replaceEvenWidth K W hW).Stable)
    (hne : (finiteContactIndices b).Nonempty)
    (hE : ∀ i ∈ finiteContactIndices b,
      (evenEnd K true).eval (T.frequency i ^ 2) - W.eval (T.frequency i ^ 2) ≤
        (evenAxis (T.denominator i)).eval (T.frequency i ^ 2)) :
    ¬ (replaceEvenWidth K W hW).HasSPR := by
  apply T.noSPR_of_finite_replay hs hne
  intro i hi
  let t := T.frequency i ^ 2
  have hp := parityEnd_bounds (T.member i) (sq_nonneg (T.frequency i))
  apply exists_member_of_parity_readings (replaceEvenWidth K W hW)
  · rw [replaceEvenWidth_lower_reading K W hW hdeg]
    exact hE i hi
  · rw [replaceEvenWidth_evenEnd]
    exact hp.2.1
  · rw [replaceEvenWidth_oddEnd]
    exact hp.2.2.1
  · rw [replaceEvenWidth_oddEnd]
    exact hp.2.2.2

end

end SPR.N7
