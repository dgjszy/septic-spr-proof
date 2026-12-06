import SPR.N7.TraceEvents
import SPR.N7.EventSigns

/-!
# Exact signs of the six physical source axes

The cubic factorization labels each axis root with its position in the
eighteen-event list. Each crossing of that channel reverses the sign.
At a simultaneous event only the channel that vanishes is read as zero.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The three positions of one source axis in the global physical order. -/
def sourceEventIndex (c : Fin 6) (j : Fin 3) : Fin 18 :=
  ![![0, 8, 12], ![1, 7, 13], ![2, 6, 14],
    ![3, 11, 15], ![4, 10, 16], ![5, 9, 17]] c j

theorem sourceChannelAt_index (c : Fin 6) (j : Fin 3) :
    sourceChannelAt (sourceEventIndex c j) = c := by
  revert c j
  decide +kernel

private theorem even_leading_neg {K : Box 7} (hs : K.Stable)
    {a : ℝ[X]} (ha : K.Contains a) : (evenAxis a).leadingCoeff < 0 := by
  have hd : (evenAxis a).natDegree = 3 := by
    rw [evenAxis_degree ha.1 (hs a ha), ha.2.1]
  have h₆ : 0 < a.coeff 6 :=
    Hurwitz.hurwitz_coeff_pos (hs a ha) (by rw [ha.1.leadingCoeff]; norm_num) 6
      (by rw [ha.2.1]; decide)
  rw [leadingCoeff, hd, coeff_evenAxis]
  norm_num [h₆]

private theorem odd_leading_neg {K : Box 7} (hs : K.Stable)
    {a : ℝ[X]} (ha : K.Contains a) : (oddAxis a).leadingCoeff < 0 := by
  have hd : (oddAxis a).natDegree = 3 := by
    rw [oddAxis_degree ha.1 (hs a ha) (by rw [ha.2.1]; decide), ha.2.1]
  have h₇ : a.coeff 7 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
  rw [leadingCoeff, hd, coeff_oddAxis]
  norm_num [h₇]

/-- Each named source axis has exactly the three indexed factors and
a negative leading coefficient. -/
theorem sourceAxis_factor {K : Box 7} (hs : K.Stable) (c : Fin 6) :
    let p := sourceAxis K c
    p.leadingCoeff < 0 ∧ p =
      C p.leadingCoeff * ∏ j : Fin 3, (X - C (sourceRootEvents K hs (sourceEventIndex c j))) := by
  let L := sourceRoots hs (parityCorner_mem K false false)
  let M := sourceRoots hs (midpoint_mem K)
  let H := sourceRoots hs (parityCorner_mem K true true)
  fin_cases c
  · exact ⟨even_leading_neg hs (parityCorner_mem K false false), L.even_factor⟩
  · change (evenCenter K).leadingCoeff < 0 ∧ evenCenter K = C (evenCenter K).leadingCoeff * _
    rw [← (axes_midpoint K).1]
    exact ⟨even_leading_neg hs (midpoint_mem K), M.even_factor⟩
  · change (evenEnd K true).leadingCoeff < 0 ∧ evenEnd K true = C (evenEnd K true).leadingCoeff * _
    rw [← evenAxis_parityCorner K true true]
    exact ⟨even_leading_neg hs (parityCorner_mem K true true), H.even_factor⟩
  · exact ⟨odd_leading_neg hs (parityCorner_mem K false false), L.odd_factor⟩
  · change (oddCenter K).leadingCoeff < 0 ∧ oddCenter K = C (oddCenter K).leadingCoeff * _
    rw [← (axes_midpoint K).2]
    exact ⟨odd_leading_neg hs (midpoint_mem K), M.odd_factor⟩
  · change (oddEnd K true).leadingCoeff < 0 ∧ oddEnd K true = C (oddEnd K true).leadingCoeff * _
    rw [← oddAxis_parityCorner K true true]
    exact ⟨odd_leading_neg hs (parityCorner_mem K true true), H.odd_factor⟩

private def signPast (s : ℕ) (j : Fin 18) : EventSign :=
  if (j : ℕ) < s then .pos else .neg

private theorem sourceSigns_from_factors (s : Fin 19) (c : Fin 6) :
    sourceSigns s c = EventSign.neg.mul
      (((signPast s (sourceEventIndex c 0)).mul (signPast s (sourceEventIndex c 1))).mul
        (signPast s (sourceEventIndex c 2))) := by
  revert s c
  decide +kernel

/-- Away from the three roots of a given channel, its actual sign is
the finite sign of that channel after the strictly earlier events. -/
theorem sourceAxis_sign_of_no_root {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (c : Fin 6) (x : ℝ)
    (hx : ∀ j, x ≠ sourceRootEvents K hs (sourceEventIndex c j)) :
    EventSign.ofReal ((sourceAxis K c).eval x) = sourceSigns (sourceEventsBefore hs x) c := by
  let s : Fin 19 := ⟨sourceEventsBefore hs x, Nat.lt_succ_of_le (sourceEventsBefore_le hs x)⟩
  have hfactor (j : Fin 3) :
      EventSign.ofReal (x - sourceRootEvents K hs (sourceEventIndex c j)) =
        signPast s (sourceEventIndex c j) := by
    unfold signPast
    have hcmp := sourceRootEvent_lt_iff hs hf (sourceEventIndex c j) x
    split_ifs with h
    · exact EventSign.ofReal_eq_pos.mpr (sub_pos.mpr (hcmp.mpr h))
    · have hge := le_of_not_gt (fun ht ↦ h (hcmp.mp ht))
      exact EventSign.ofReal_eq_neg.mpr (sub_neg.mpr (lt_of_le_of_ne hge (hx j)))
  obtain ⟨hl, hfac⟩ := sourceAxis_factor hs c
  have h := congrArg (eval x) hfac
  simp only [Fin.prod_univ_three, eval_mul, eval_sub, eval_X, eval_C] at h
  rw [h, EventSign.ofReal_mul, EventSign.ofReal_mul, EventSign.ofReal_mul,
    EventSign.ofReal_eq_neg.mpr hl, hfactor 0, hfactor 1, hfactor 2]
  exact (sourceSigns_from_factors s c).symm

/-- A nonzero channel has its finite sign at the sample, even if a
different channel has a root there. -/
theorem sourceAxis_sign_of_eval_ne_zero {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (c : Fin 6) (x : ℝ) (hx : (sourceAxis K c).eval x ≠ 0) :
    EventSign.ofReal ((sourceAxis K c).eval x) = sourceSigns (sourceEventsBefore hs x) c := by
  apply sourceAxis_sign_of_no_root hs hf
  intro j h
  have hzero := sourceRootEvents_channel_zero hs (sourceEventIndex c j)
  rw [sourceChannelAt_index, ← h] at hzero
  exact hx hzero

/-- At a physical root the indicated channel is zero and all the other
channels retain the signs immediately before the event. -/
theorem sourceAxis_sign_at_root {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (i : Fin 18) (c : Fin 6) :
    EventSign.ofReal ((sourceAxis K c).eval (sourceRootEvents K hs i)) =
      if c = sourceChannelAt i then .zero else sourceSigns i c := by
  by_cases he : c = sourceChannelAt i
  · subst c
    rw [if_pos rfl]
    exact EventSign.ofReal_eq_zero.mpr (sourceRootEvents_channel_zero hs i)
  · rw [if_neg he]
    have hcnt : sourceEventsBefore hs (sourceRootEvents K hs i) = (i : ℕ) := by
      have hm := sourceRootEvents_strictMono hs hf
      have hset : Finset.univ.filter (fun j ↦ sourceRootEvents K hs j < sourceRootEvents K hs i) =
          Finset.Iio i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, hm.lt_iff_lt]
      rw [sourceEventsBefore, hset, Fin.card_Iio]
    rw [← hcnt]
    apply sourceAxis_sign_of_no_root hs hf
    intro j hj
    have hi := (sourceRootEvents_strictMono hs hf).injective hj
    exact he ((sourceChannelAt_index c j).symm.trans (congrArg sourceChannelAt hi.symm))

end

end SPR.N7
