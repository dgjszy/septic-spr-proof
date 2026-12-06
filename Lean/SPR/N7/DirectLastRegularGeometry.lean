import SPR.N7.LastWordFlatLateCompanion
import SPR.N7.DirectLastJointEarlyReadout
import SPR.N7.DirectLastFlatDecrease
import SPR.N7.DirectFlatContactZeros
import SPR.N7.DirectLastNormalizedMiddle
import SPR.N7.DirectLastHeadScale
import SPR.N7.LastWordFlatParameterIdentity

/-!
# The true direct cubic-width chart reads the same flat geometry

The early angular window, first distance height, two late roots, and
strictly decreasing residual are all read from the original width.
No new lower row or pole is introduced by the positive frequency change.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The endpoint and its Cayley parameter describe the same frequency map. -/
theorem lastWordFlat_pole_at_physical {T t : ℝ} (ht : 0 < t) :
    let h := lastWordCayleyCoordinate T 0
    lastWordFlatPole T t = directFlatParameter h (lastWordCayleyCoordinate T t) := by
  let h := lastWordCayleyCoordinate T 0
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hT : T = directPhysicalEndpoint h := by
    have h₀ := lastWordCayleyFrequency_coordinate T 0
    unfold directPhysicalEndpoint lastWordCayleyFrequency at *
    linarith only [h₀]
  have he := lastWordFlat_pole_readout hh (lastWordCayleyCoordinate_strictMono T ht)
  dsimp only at he
  change T = h⁻¹ - h at hT
  rw [← hT, lastWordCayleyFrequency_coordinate] at he
  exact he

/-- The genuine direct cubic chart places the two late roots in
one flat quadratic with its actual positive decreasing residual. -/
theorem DirectLastCayleyData.flat_filled_roots {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q}
    (D : DirectLastCayleyData N) (h₃ : 0 < N.width.coeff 3) :
    let A := N.center
    let h := lastWordCayleyCoordinate A 0
    let r := lastWordCayleyCoordinate A (-D.T)
    let P := directPhysicalSymmetric h r D.σ D.δ
    let g := directResidualG P.1 P.2.1 P.2.2
    let u (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
    let t (i : Fin 7) := lastWordFlatFrequency A (Q.x i / N.scale)
    0 < g (t 4) ∧ directFilledQuadratic (u 0) (u 1) (u 2) (g (t 4)) (t 4) = 0 ∧
      directFilledQuadratic (u 0) (u 1) (u 2) (g (t 4)) (t 5) ≤ 0 := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let r := lastWordCayleyCoordinate A (-D.T)
  let P := directPhysicalSymmetric h r D.σ D.δ
  let g := directResidualG P.1 P.2.1 P.2.2
  let u (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
  let t (i : Fin 7) := lastWordFlatFrequency A (Q.x i / N.scale)
  let q (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
  let a (i : Fin 7) := lastWordCayleyCoordinate A (Q.x i / N.scale)
  have hr : 0 < r := lastWordCayleyCoordinate_pos _ _
  have hrh : r < h := lastWordCayleyCoordinate_strictMono A (neg_lt_zero.mpr D.T_pos)
  have hqp (i : Fin 3) : 0 < Q.p i / N.scale :=
    div_pos (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))) N.scale_pos
  have hat (i : Fin 7) : 0 < Q.x i / N.scale := div_pos (Q.x_pos i) N.scale_pos
  have hq (i : Fin 3) : h < q i := lastWordCayleyCoordinate_strictMono A (hqp i)
  have ha (i : Fin 7) : h < a i := lastWordCayleyCoordinate_strictMono A (hat i)
  have hFreq (i : Fin 7) : lastWordCayleyFrequency A (a i) = Q.x i / N.scale :=
    lastWordCayleyFrequency_coordinate _ _
  have hUni (i : Fin 3) : u i = directFlatParameter h (q i) :=
    lastWordFlat_pole_at_physical (hqp i)
  have htUni (i : Fin 7) : t i = directFlatParameter h (a i) - (directFlatParameter h (a i))⁻¹ := by
    have he := lastWordCayleyFrequency_coordinate 0 (t i)
    change lastWordCayleyFrequency 0 (lastWordFlatPole A (Q.x i / N.scale)) = t i at he
    rw [lastWordFlat_pole_at_physical (hat i), lastWordCayleyFrequency, zero_add] at he
    exact he.symm
  have hUpper (i : Fin 7) : t i < A := lastWordFlatFrequency_lt (hat i)
  have hOrd : t 4 < t 5 :=
    lastWordFlatFrequency_strictMonoOn A (hat 4) (hat 5)
      (div_lt_div_of_pos_right (Q.x_order (by decide : (4 : Fin 7) < 5)) N.scale_pos)
  have hPast : t 5 < u 2 - (u 2)⁻¹ := by
    have h := lastWordFlatFrequency_strictMonoOn A (hat 5) (hqp 2)
      (div_lt_div_of_pos_right Q.second_p N.scale_pos)
    have hp := lastWordCayleyFrequency_coordinate 0 (lastWordFlatFrequency A (Q.p 2 / N.scale))
    change lastWordCayleyFrequency 0 (u 2) = _ at hp
    rw [lastWordCayleyFrequency, zero_add] at hp
    exact hp ▸ h
  have hLate (i : Fin 2) :
      let j : Fin 7 := ⟨4 + i.val, by omega⟩
      directFilledQuadratic (u 0) (u 1) (u 2) (g (t j)) (t j) = 0 := by
    dsimp only
    let j : Fin 7 := ⟨4 + i.val, by omega⟩
    have hZero : (lastWordCayleyFrequency A (a j) - Q.x 4 / N.scale) *
        (lastWordCayleyFrequency A (a j) - Q.x 5 / N.scale) = 0 := by
      rw [hFreq]
      fin_cases i <;> simp [j]
    have hRel := directResidual_factor_ratio N.amp_pos (lastWordCayleyCoordinate_pos _ _)
      (lastWordCayleyCoordinate_pos _ _) (lastWordCayleyCoordinate_pos _ _)
      (lastWordCayleyCoordinate_pos _ _) hr D.δ_pos D.discriminant D.factor false
      (by simp only [Bool.false_eq_true, if_false]; exact hZero)
    change directFilledQuadratic (u 0) (u 1) (u 2) (g (t j)) (t j) = 0
    rw [hUni 0, hUni 1, hUni 2]
    exact htUni j ▸ directPhysicalContact_flat_zero hr hrh D.δ_pos D.discriminant
      (hq 0) (hq 1) (hq 2) (ha j) false hRel
  obtain ⟨hgOrd, hg⟩ := D.flat_residual_decreasing h₃
  have h4 : directFilledQuadratic (u 0) (u 1) (u 2) (g (t 4)) (t 4) = 0 := hLate 0
  have h5 : directFilledQuadratic (u 0) (u 1) (u 2) (g (t 5)) (t 5) = 0 := hLate 1
  have hU (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  exact ⟨hg (t 4) (hUpper 4).le, h4, lastWord_filled_quadratic_nonpos (d := t 4) (hU 0) (hU 1) (hU 2)
    hPast (hgOrd (hUpper 4).le (hUpper 5).le hOrd).le h5⟩

end SPR.N7
