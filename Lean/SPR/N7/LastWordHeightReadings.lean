import SPR.N7.DirectLastRows
import SPR.N7.OriginLastRows
import SPR.N7.ReciprocalEndpointReference
import SPR.General.FiniteContactMoment

/-!
# The direct and reflected actual seven signed heights

The normalized even reference and the selected odd axis give
the actual height. Simultaneously reversing the zero-end rows
and both axes introduces the exact additional reciprocal factor
and preserves the required orientation of the seven nodes.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

private theorem scale_evenAxis (a : ℝ[X]) (c : ℝ) :
    evenAxis (C c * a) = C c * evenAxis a := by
  ext i
  simp only [coeff_evenAxis, coeff_C_mul]
  ring

private theorem scale_oddAxis (a : ℝ[X]) (c : ℝ) :
    oddAxis (C c * a) = C c * oddAxis a := by
  ext i
  simp only [coeff_oddAxis, coeff_C_mul]
  ring

private theorem alternating_weight_pos {t : Fin 7 → ℝ} (ht : StrictMono t)
    {u : ℝ} {i : Fin 7} (hu : 0 < (-1 : ℝ) ^ (6 - i.val) * u) :
    0 < u / nodeDenominator t i := by
  have hd := signed_nodeDenominator_pos ht i
  have hs : ((-1 : ℝ) ^ (6 - i.val)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hh := mul_pos hu hd
  have hprod : 0 < u * nodeDenominator t i := by
    have he : ((-1 : ℝ) ^ (6 - i.val) * u) *
        ((-1 : ℝ) ^ (6 - i.val) * nodeDenominator t i) =
        ((-1 : ℝ) ^ (6 - i.val)) ^ 2 * (u * nodeDenominator t i) := by ring
    rw [he, hs, one_mul] at hh
    exact hh
  rw [div_pos_iff]
  exact mul_pos_iff.mp hprod

/-- One direct normalized height is the original signed height multiplied
by the same positive scale for all seven actual rows. -/
theorem FiniteContactWitness.direct_last_height {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) (i : Fin 7) :
    let t := fun j ↦ T.frequency (directLastRow j) ^ 2
    (oddEnd K (directLastOdd i)).eval (t i) =
      (evenAxis B.core).eval (t i) * (B.scale * T.height (directLastRow i)) ∧
      0 < -(B.scale * T.height (directLastRow i)) / nodeDenominator t i := by
  let t (j : Fin 7) := T.frequency (directLastRow j) ^ 2
  have hmem : directLastRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1, hk]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨hw, _, hsign, hvalu⟩ := T.physical _ hmem
  obtain ⟨_, hord, hrows⟩ := T.direct_last_rows hs hf D B hk hword
  obtain ⟨hno, hdeg, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hb : numeratorPoly D.weak = C B.scale * B.core := by simpa [hno] using B.factor
  have hb₇ : (numeratorPoly D.weak).coeff 7 = 0 := by
    rw [hb, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (show B.core.natDegree < 7 by omega), mul_zero]
  have hτ := T.orientation_pos (Or.inr hb₇)
  refine ⟨?_, alternating_weight_pos hord ?_⟩
  · have h := (physical_height_axes hw.ne' hvalu).2
    have hEven := congrArg evenAxis hb
    rw [scale_evenAxis] at hEven
    rw [(hrows i).2.2.2, oddAxis_parityCorner, hEven, eval_mul, eval_C] at h
    simpa only [t, mul_assoc, mul_comm, mul_left_comm] using h
  · have hsign' := pos_of_mul_pos_right hsign hτ.le
    change 0 < (-1 : ℝ) ^ (7 - i.val) * T.height (directLastRow i) at hsign'
    rw [show 7 - i.val = (6 - i.val) + 1 by omega, pow_succ] at hsign'
    have h := mul_pos B.scale_pos hsign'
    convert h using 1 <;> ring

/-- With reversed order the true normalized reflected height gains
the factor given by the original squared frequency. -/
theorem FiniteContactWitness.origin_last_height {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) (i : Fin 7) :
    let t := fun j ↦ ((T.frequency (originLastRow j)) ^ 2)⁻¹
    let gain := (T.frequency (originLastRow i)) ^ 2 * B.scale
    (oddAxis ((originLastCorner K i).reflect 7)).eval (t i) =
      (evenAxis (B.core.reflect 6)).eval (t i) * (-(gain * T.height (originLastRow i))) ∧
      0 < (gain * T.height (originLastRow i)) / nodeDenominator t i := by
  let t (j : Fin 7) := ((T.frequency (originLastRow j)) ^ 2)⁻¹
  let w := T.frequency (originLastRow i)
  let a := originLastCorner K i
  have hmem : originLastRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1, hk]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i.rev)
  obtain ⟨hw, _, hsign, hvalu⟩ := T.physical _ hmem
  obtain ⟨hord, hrows⟩ := T.origin_last_rows hs hf D B hk hword
  obtain ⟨hor, hdeg, _⟩ := origin_reference_core_geometry hs hf D B hk
  have hb : numeratorPoly D.weak = C B.scale * (X * B.core) := by simpa [hor] using B.factor
  have hb₀ : (numeratorPoly D.weak).coeff 0 = 0 := by rw [hb, coeff_C_mul]; simp
  have hτ := T.orientation_pos (Or.inl hb₀)
  have hgain : 0 < w ^ 2 * B.scale := mul_pos (sq_pos_of_pos hw) B.scale_pos
  refine ⟨?_, alternating_weight_pos hord ?_⟩
  · have h := (physical_height_axes hw.ne' hvalu).1
    have hOdd := congrArg oddAxis hb
    rw [scale_oddAxis, oddAxis_X_mul] at hOdd
    rw [(hrows i).2.2.2.1, hOdd, eval_mul, eval_C] at h
    change (evenAxis a).eval (w ^ 2) =
      -(w ^ 2) * (B.scale * (evenAxis B.core).eval (w ^ 2)) * T.height (originLastRow i) at h
    have ha : K.Contains a := parityCorner_mem K (!directLastOdd i) (!directLastEven i)
    have ht : (t i)⁻¹ = w ^ 2 := inv_inv _
    have he (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
        (p.reflect 3).eval (t i) = (t i) ^ 3 * p.eval (w ^ 2) := by
      have he := eval_reflect_inverse hp (sq_pos_of_pos hw).ne'
      simpa only [t, w, inv_inv] using he
    rw [(axes_reflect_seven ha.2.1.le).2, (axes_reflect_six hdeg.le).1, eval_neg, eval_neg,
      he _ (evenAxis_degree_le ha.2.1.le),
      he _ (evenAxis_degree_le (hdeg.le.trans (by decide : 6 ≤ 7))), h]
    ring
  · have hsign' := pos_of_mul_pos_right hsign hτ.le
    have hi : (originLastRow i).val = 7 - i.val := by
      rw [originLastRow, Fin.val_succ, Fin.val_rev]
      have hi₀ := i.isLt
      omega
    rw [hi, show 7 - (7 - i.val) = i.val by omega] at hsign'
    have he : (-1 : ℝ) ^ (6 - i.val) = (-1) ^ i.val := by
      have hp : (6 - i.val) % 2 = i.val % 2 := by
        have hi₀ := i.isLt
        omega
      calc
        _ = (-1 : ℝ) ^ ((6 - i.val) % 2) := neg_one_pow_eq_pow_mod_two _
        _ = (-1 : ℝ) ^ (i.val % 2) := congrArg (fun n : ℕ ↦ (-1 : ℝ) ^ n) hp
        _ = _ := (neg_one_pow_eq_pow_mod_two _).symm
    rw [he]
    convert mul_pos hgain hsign' using 1 <;> ring

end SPR.N7
