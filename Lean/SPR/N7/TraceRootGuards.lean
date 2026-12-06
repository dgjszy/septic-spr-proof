import SPR.N7.TraceReadouts

/-!
# Strict guards on the other parity at a real root event

At either a source or a reference root, weak pairing against every
actual parity mixture forces the opposite parity's two endpoints
to share the remaining strict reference sign. These are the strict
end sign tests of the finite transitions.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound EventSign

noncomputable section

/-- Every source channel is the indicated parity axis of an actual
member, including the midpoint channels. -/
theorem sourceAxis_is_actual {K : Box 7} (c : Fin 6) :
    ∃ a, K.Contains a ∧
      (if (c : ℕ) < 3 then evenAxis a else oddAxis a) = sourceAxis K c := by
  fin_cases c
  · exact ⟨_, parityCorner_mem K false false, rfl⟩
  · exact ⟨_, midpoint_mem K, (axes_midpoint K).1⟩
  · exact ⟨_, parityCorner_mem K true false, rfl⟩
  · exact ⟨_, parityCorner_mem K false false, rfl⟩
  · exact ⟨_, midpoint_mem K, (axes_midpoint K).2⟩
  · exact ⟨_, parityCorner_mem K false true, rfl⟩

private theorem sourceSigns_eq_of_product_pos {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    {x y : ℝ} (c : Fin 6) (h : 0 < y * (sourceAxis K c).eval x) :
    sourceSigns (sourceEventsBefore hs x) c = ofReal y := by
  have hne : (sourceAxis K c).eval x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact (lt_irrefl 0) h
  rw [← sourceAxis_sign_of_eval_ne_zero hs hf c x hne]
  exact (ofReal_eq_of_mul_pos h).symm

/-- At an even root event both odd ends have the sign of the reduced
odd reference axis. The arriving reference or source root can share
the event with a root of the same parity. -/
theorem odd_guard_of_even_event {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) {x : ℝ} (hx : 0 < x)
    (hroot : (evenAxis (numeratorPoly D.weak)).eval x = 0 ∨
      ∃ a, K.Contains a ∧ (evenAxis a).eval x = 0) :
    let s := sourceEventsBefore hs x
    let q := ofReal ((comparisonOdd (numeratorPoly D.weak)).eval x)
    sourceSigns s 3 = q ∧ sourceSigns s 5 = q := by
  have h (o : Bool) : 0 < (oddAxis (numeratorPoly D.weak)).eval x * (oddEnd K o).eval x := by
    rcases hroot with hz | ⟨a, ha, hz⟩
    · exact (reference_root_strict_pairing hs hf D hx).1 hz o
    · exact (source_root_strict_pairing hs hf D ha hx).1 hz o
  have hq := (comparisonAxis_signs (b := numeratorPoly D.weak) hx).2
  exact ⟨(sourceSigns_eq_of_product_pos hs hf 3 (h false)).trans hq.symm,
    (sourceSigns_eq_of_product_pos hs hf 5 (h true)).trans hq.symm⟩

/-- At an odd root event both even ends have the sign of the reduced
even reference axis. -/
theorem even_guard_of_odd_event {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) {x : ℝ} (hx : 0 < x)
    (hroot : (oddAxis (numeratorPoly D.weak)).eval x = 0 ∨
      ∃ a, K.Contains a ∧ (oddAxis a).eval x = 0) :
    let s := sourceEventsBefore hs x
    let p := ofReal ((comparisonEven (numeratorPoly D.weak)).eval x)
    sourceSigns s 0 = p ∧ sourceSigns s 2 = p := by
  have h (e : Bool) : 0 < (evenAxis (numeratorPoly D.weak)).eval x * (evenEnd K e).eval x := by
    rcases hroot with hz | ⟨a, ha, hz⟩
    · exact (reference_root_strict_pairing hs hf D hx).2 hz e
    · exact (source_root_strict_pairing hs hf D ha hx).2 hz e
  have hp := (comparisonAxis_signs (b := numeratorPoly D.weak) hx).1
  exact ⟨(sourceSigns_eq_of_product_pos hs hf 0 (h false)).trans hp.symm,
    (sourceSigns_eq_of_product_pos hs hf 2 (h true)).trans hp.symm⟩

/-- The source-event guards apply at each indexed physical root with
the parity supplied by its actual channel. -/
theorem sourceEvent_root_guards {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (i : Fin 18) :
    let x := sourceRootEvents K hs i
    let s := sourceEventsBefore hs x
    let p := ofReal ((comparisonEven (numeratorPoly D.weak)).eval x)
    let q := ofReal ((comparisonOdd (numeratorPoly D.weak)).eval x)
    (((sourceChannelAt i : ℕ) < 3) → sourceSigns s 3 = q ∧ sourceSigns s 5 = q) ∧
      (¬ ((sourceChannelAt i : ℕ) < 3) → sourceSigns s 0 = p ∧ sourceSigns s 2 = p) := by
  obtain ⟨a, ha, haxis⟩ := sourceAxis_is_actual (K := K) (sourceChannelAt i)
  have hz := sourceRootEvents_channel_zero hs i
  constructor
  · intro he
    have h := odd_guard_of_even_event hs hf D (sourceRootEvents_pos hs i)
    rw [if_pos he] at haxis
    exact h (Or.inr ⟨a, ha, by rwa [haxis]⟩)
  · intro ho
    have h := even_guard_of_odd_event hs hf D (sourceRootEvents_pos hs i)
    rw [if_neg ho] at haxis
    exact h (Or.inr ⟨a, ha, by rwa [haxis]⟩)

end

end SPR.N7
