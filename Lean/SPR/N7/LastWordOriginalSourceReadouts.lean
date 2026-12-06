import SPR.N7.LastWordHeightReadings
import SPR.N7.OriginLastSourceRoots
import SPR.N7.DirectLastSourceRoots

/-!
# Both original upper height rows keep the same ordinary odd width

The reflected branch uses the reflected even width without a
member-dependent amplitude normalization. The direct branch
uses the ordinary physical odd width. Both alternating height
lists are the real heights of the original witness.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The negative cubic reference is the actual monic node product times minus one. -/
theorem lastWord_sourceTriple_nodeProduct (p : Fin 3 → ℝ) :
    sourceTriple (p 0) (p 1) (p 2) = C (-1 : ℝ) * nodeProduct p := by
  rw [nodeProduct, Fin.prod_univ_three]
  unfold sourceTriple
  rw [map_neg, map_one]
  ring

/-- The whole ordinary odd width adds directly to its lower endpoint. -/
theorem lastWord_direct_odd_width (K : Box 7) :
    oddEnd K true = oddEnd K false + oddWidth K := by
  apply Polynomial.funext
  intro t
  rw [eval_add, ← eval_oddEnd_sub_oddEnd]
  ring

/-- Both reciprocal even corners give the same odd value for a fixed
original even choice, with one reflected ordinary odd width. -/
theorem lastWord_origin_odd_width (K : Box 7) (e : Bool) :
    oddAxis ((parityCorner K false e).reflect 7) =
      oddAxis ((parityCorner K true false).reflect 7) + reciprocalOddWidth K := by
  have ha := (parityCorner_mem K false e).2.1.le
  have hb := (parityCorner_mem K true false).2.1.le
  rw [(axes_reflect_seven ha).2, (axes_reflect_seven hb).2,
    evenAxis_parityCorner, evenAxis_parityCorner, reciprocalOddWidth]
  have he : evenWidth K = evenEnd K true - evenEnd K false := by
    apply Polynomial.funext
    intro t
    rw [eval_sub, eval_evenEnd_sub_evenEnd]
  rw [he, reflect_sub]
  ring

/-- All the true direct height signs use the same reference at the
same seven physical frequencies, with the same two upper widths. -/
theorem FiniteContactWitness.direct_last_source_weights {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5])
    (hF : ∀ i, (evenAxis B.core).eval (T.frequency (directLastRow i) ^ 2) ≠ 0) :
    let t (i : Fin 7) := T.frequency (directLastRow i) ^ 2
    let H := oddEnd K false
    let V := oddWidth K
    ∀ i, 0 < -((H.eval (t i) +
      (if i = 2 then V.eval (t 2) else 0) + (if i = 3 then V.eval (t 3) else 0)) /
        (evenAxis B.core).eval (t i)) / nodeDenominator t i := by
  intro t H V i
  obtain ⟨he, hh⟩ := T.direct_last_height hs hf D B hk hw i
  have hsource :
      (oddEnd K (directLastOdd i)).eval (t i) =
        H.eval (t i) + (if i = 2 then V.eval (t 2) else 0) +
          (if i = 3 then V.eval (t 3) else 0) := by
    fin_cases i <;> simp [directLastOdd, H, V, lastWord_direct_odd_width]
  rw [← hsource, he, mul_div_cancel_left₀ _ (hF i)]
  exact hh

/-- The reciprocal witnesses keep all seven original height signs
under reflection, with the full cubic reflected odd width. -/
theorem FiniteContactWitness.origin_last_source_weights {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5])
    (hF : ∀ i, (evenAxis (B.core.reflect 6)).eval (((T.frequency (originLastRow i)) ^ 2)⁻¹) ≠ 0) :
    let t (i : Fin 7) := ((T.frequency (originLastRow i)) ^ 2)⁻¹
    let H := oddAxis ((parityCorner K true false).reflect 7)
    let V := reciprocalOddWidth K
    ∀ i, 0 < -((H.eval (t i) +
      (if i = 2 then V.eval (t 2) else 0) + (if i = 3 then V.eval (t 3) else 0)) /
        (evenAxis (B.core.reflect 6)).eval (t i)) / nodeDenominator t i := by
  intro t H V i
  obtain ⟨he, hh⟩ := T.origin_last_height hs hf D B hk hw i
  have hlo (e : Bool) :
      oddAxis ((parityCorner K true e).reflect 7) = H := by
    cases e
    · rfl
    · exact (reciprocal_corner_even_gap K true).1.symm
  have hsource :
      (oddAxis ((originLastCorner K i).reflect 7)).eval (t i) =
        H.eval (t i) + (if i = 2 then V.eval (t 2) else 0) +
          (if i = 3 then V.eval (t 3) else 0) := by
    unfold originLastCorner
    fin_cases i <;> simp [directLastOdd, directLastEven, hlo, H, V, lastWord_origin_odd_width]
  rw [← hsource, he, mul_div_cancel_left₀ _ (hF i), neg_neg]
  exact hh

end SPR.N7
