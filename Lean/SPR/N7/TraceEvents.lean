import SPR.N7.ContactWordRealization
import SPR.N7.SourceEventPositions
import SPR.N7.PhaseWordSieve

/-!
# Real events of a finite contact trace

The event locations are genuine squared frequencies. Finset union
combines equal positions before sorting. A reference and a contact
cannot coincide. At any reference and physical root coincidence their
axes have the same parity, and a contact can only meet a nonselected
physical axis.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The six polynomials of the source sign table, using the actual
lower, midpoint, and upper real and imaginary axes. -/
def sourceAxis (K : Box 7) : Fin 6 → ℝ[X] :=
  ![evenEnd K false, evenCenter K, evenEnd K true,
    oddEnd K false, oddCenter K, oddEnd K true]

/-- The source sign channel attached to the indicated physical root. -/
def sourceChannelAt (i : Fin 18) : Fin 6 :=
  sourceChannels[i.val]'(by
    simpa only [sourceChannels, List.length_cons, List.length_nil] using i.isLt)

private theorem eval_evenRoot_zero {a : ℝ[X]} (R : AxisRoots 7 a) (j : Fin 3) :
    (evenAxis a).eval (R.even j) = 0 := by
  rw [R.even_factor, eval_C_mul, eval_prod]
  have hp : (∏ i, (X - C (R.even i) : ℝ[X]).eval (R.even j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [hp, mul_zero]

private theorem eval_oddRoot_zero {a : ℝ[X]} (R : AxisRoots 7 a) (j : Fin 3) :
    (oddAxis a).eval (R.odd j) = 0 := by
  rw [R.odd_factor, eval_C_mul, eval_prod]
  have hp : (∏ i, (X - C (R.odd i) : ℝ[X]).eval (R.odd j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [hp, mul_zero]

/-- Each physical root event is a root of exactly the axis indicated by
the fixed channel order. -/
theorem sourceRootEvents_channel_zero {K : Box 7} (hs : K.Stable) (i : Fin 18) :
    (sourceAxis K (sourceChannelAt i)).eval (sourceRootEvents K hs i) = 0 := by
  let L := sourceRoots hs (parityCorner_mem K false false)
  let M := sourceRoots hs (midpoint_mem K)
  let H := sourceRoots hs (parityCorner_mem K true true)
  have hLE (j : Fin 3) : (evenEnd K false).eval (L.even j) = 0 := eval_evenRoot_zero L j
  have hLO (j : Fin 3) : (oddEnd K false).eval (L.odd j) = 0 := eval_oddRoot_zero L j
  have hME (j : Fin 3) : (evenCenter K).eval (M.even j) = 0 := by
    rw [← (axes_midpoint K).1]
    exact eval_evenRoot_zero M j
  have hMO (j : Fin 3) : (oddCenter K).eval (M.odd j) = 0 := by
    rw [← (axes_midpoint K).2]
    exact eval_oddRoot_zero M j
  have hHE (j : Fin 3) : (evenEnd K true).eval (H.even j) = 0 := by
    rw [← evenAxis_parityCorner K true true]
    exact eval_evenRoot_zero H j
  have hHO (j : Fin 3) : (oddEnd K true).eval (H.odd j) = 0 := by
    rw [← oddAxis_parityCorner K true true]
    exact eval_oddRoot_zero H j
  fin_cases i
  · exact hLE 0
  · exact hME 0
  · exact hHE 0
  · exact hLO 0
  · exact hMO 0
  · exact hHO 0
  · exact hHE 1
  · exact hME 1
  · exact hLE 1
  · exact hHO 1
  · exact hMO 1
  · exact hLO 1
  · exact hLE 2
  · exact hME 2
  · exact hHE 2
  · exact hLO 2
  · exact hMO 2
  · exact hHO 2

theorem sourceRootEvents_pos {K : Box 7} (hs : K.Stable) (i : Fin 18) :
    0 < sourceRootEvents K hs i := by
  let L := sourceRoots hs (parityCorner_mem K false false)
  let M := sourceRoots hs (midpoint_mem K)
  let H := sourceRoots hs (parityCorner_mem K true true)
  fin_cases i
  · exact L.even_pos 0
  · exact M.even_pos 0
  · exact H.even_pos 0
  · exact L.odd_pos 0
  · exact M.odd_pos 0
  · exact H.odd_pos 0
  · exact H.even_pos 1
  · exact M.even_pos 1
  · exact L.even_pos 1
  · exact H.odd_pos 1
  · exact M.odd_pos 1
  · exact L.odd_pos 1
  · exact L.even_pos 2
  · exact M.even_pos 2
  · exact H.even_pos 2
  · exact L.odd_pos 2
  · exact M.odd_pos 2
  · exact H.odd_pos 2

private theorem ref_even_root_source_odd_strict {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) {x : ℝ} (hx : 0 < x)
    (hz : (evenAxis (numeratorPoly D.weak)).eval x = 0) (c : Fin 6) (hc : 3 ≤ (c : ℕ)) :
    0 < (oddAxis (numeratorPoly D.weak)).eval x * (sourceAxis K c).eval x := by
  have h := (reference_root_strict_pairing hs hf D hx).1 hz
  fin_cases c
  · norm_num at hc
  · norm_num at hc
  · norm_num at hc
  · exact h false
  · change 0 < (oddAxis (numeratorPoly D.weak)).eval x * (oddCenter K).eval x
    rw [oddCenter, eval_C_mul, eval_add]
    linarith only [h true, h false]
  · exact h true

private theorem ref_odd_root_source_even_strict {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) {x : ℝ} (hx : 0 < x)
    (hz : (oddAxis (numeratorPoly D.weak)).eval x = 0) (c : Fin 6) (hc : (c : ℕ) < 3) :
    0 < (evenAxis (numeratorPoly D.weak)).eval x * (sourceAxis K c).eval x := by
  have h := (reference_root_strict_pairing hs hf D hx).2 hz
  fin_cases c
  · exact h false
  · change 0 < (evenAxis (numeratorPoly D.weak)).eval x * (evenCenter K).eval x
    rw [evenCenter, eval_C_mul, eval_add]
    linarith only [h true, h false]
  · exact h true
  · norm_num at hc
  · norm_num at hc
  · norm_num at hc

/-- If a reference root and a physical root share a positive event,
their parities must agree. This includes midpoint root coincidences. -/
theorem shared_root_same_parity {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (i : Fin B.rootCount) (j : Fin 18) (h : B.rootEvent i = sourceRootEvents K hs j) :
    B.rootLevel i % 2 = 1 ↔ (sourceChannelAt j : ℕ) < 3 := by
  have hsz := sourceRootEvents_channel_zero hs j
  have hp := sourceRootEvents_pos hs j
  constructor
  · intro hi
    by_contra! hc
    have hz := B.even_axis_root i hi
    rw [h] at hz
    have hpos := ref_even_root_source_odd_strict hs hf D hp hz _ hc
    rw [hsz, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  · intro hj
    by_contra hi
    have hi' : B.rootLevel i % 2 = 0 := by omega
    have hz := B.odd_axis_root i hi'
    rw [h] at hz
    have hpos := ref_odd_root_source_even_strict hs hf D hp hz _ hj
    rw [hsz, mul_zero] at hpos
    exact (lt_irrefl 0) hpos

private theorem axes_not_both_zero {a : ℝ[X]} (ha : IsHurwitz a) {x : ℝ} (hx : 0 < x) :
    ¬ ((evenAxis a).eval x = 0 ∧ (oddAxis a).eval x = 0) := by
  rintro ⟨he, ho⟩
  apply Segment.value_ne_zero ha (z := axis (Real.sqrt x)) (by simp [axis])
  unfold axis
  apply Complex.ext
  · rw [value_evenAxis, Real.sq_sqrt hx.le, he, Complex.zero_re]
  · rw [value_oddAxis, Real.sq_sqrt hx.le, ho, mul_zero, Complex.zero_im]

/-- At a positive root of an actual member's even axis the odd
reference axis pairs strictly with each actual odd end. The dual
statement holds at a root of an actual odd axis. -/
theorem source_root_strict_pairing {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) {a : ℝ[X]} (ha : K.Contains a) {x : ℝ} (hx : 0 < x) :
    let b := numeratorPoly D.weak
    ((evenAxis a).eval x = 0 → ∀ o : Bool, 0 < (oddAxis b).eval x * (oddEnd K o).eval x) ∧
      ((oddAxis a).eval x = 0 → ∀ e : Bool, 0 < (evenAxis b).eval x * (evenEnd K e).eval x) := by
  dsimp only
  let b := numeratorPoly D.weak
  obtain ⟨_, _, _, hw, _⟩ := weakReference_properties hs D
  have nonneg (d : ℝ[X]) (hd : K.Contains d) :
      0 ≤ (evenAxis b).eval x * (evenAxis d).eval x +
        x * (oddAxis b).eval x * (oddAxis d).eval x := by
    have h := pairing_nonneg (hs d hd) (hw d hd) (Real.sqrt x)
    rw [pairing_axes, Real.sq_sqrt hx.le] at h
    exact h
  constructor
  · intro he o
    let d := parityMix a (parityCorner K false o)
    have hd : K.Contains d := parityMix_mem ha (parityCorner_mem K false o)
    have hde : (evenAxis d).eval x = 0 := by
      rwa [evenAxis_parityMix ha (parityCorner_mem K false o)]
    have hdo : oddAxis d = oddEnd K o := by
      rw [oddAxis_parityMix ha (parityCorner_mem K false o), oddAxis_parityCorner]
    have hQ : (oddAxis b).eval x ≠ 0 := by
      intro hz
      have h := (reference_root_strict_pairing hs hf D hx).2 hz false
      have h' := (reference_root_strict_pairing hs hf D hx).2 hz true
      have bounds := parityEnd_bounds ha hx.le
      rcases le_or_gt 0 ((evenAxis b).eval x) with hP | hP
      · have hmul := mul_le_mul_of_nonneg_left bounds.1 hP
        rw [he, mul_zero] at hmul
        exact (not_lt_of_ge hmul) h
      · have hmul := mul_le_mul_of_nonpos_left bounds.2.1 hP.le
        rw [he, mul_zero] at hmul
        exact (not_lt_of_ge hmul) h'
    have hO : (oddEnd K o).eval x ≠ 0 := by
      intro hz
      exact axes_not_both_zero (hs d hd) hx ⟨hde, by rwa [hdo]⟩
    have h := nonneg d hd
    rw [hde, hdo, mul_zero, zero_add, mul_assoc] at h
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h hx)
      (mul_ne_zero hQ hO).symm
  · intro ho e
    let d := parityMix (parityCorner K e false) a
    have hd : K.Contains d := parityMix_mem (parityCorner_mem K e false) ha
    have hdo : (oddAxis d).eval x = 0 := by
      rwa [oddAxis_parityMix (parityCorner_mem K e false) ha]
    have hde : evenAxis d = evenEnd K e := by
      rw [evenAxis_parityMix (parityCorner_mem K e false) ha, evenAxis_parityCorner]
    have hP : (evenAxis b).eval x ≠ 0 := by
      intro hz
      have h := (reference_root_strict_pairing hs hf D hx).1 hz false
      have h' := (reference_root_strict_pairing hs hf D hx).1 hz true
      have bounds := (parityEnd_bounds ha hx.le).2.2
      rcases le_or_gt 0 ((oddAxis b).eval x) with hQ | hQ
      · have hmul := mul_le_mul_of_nonneg_left bounds.1 hQ
        rw [ho, mul_zero] at hmul
        exact (not_lt_of_ge hmul) h
      · have hmul := mul_le_mul_of_nonpos_left bounds.2 hQ.le
        rw [ho, mul_zero] at hmul
        exact (not_lt_of_ge hmul) h'
    have hE : (evenEnd K e).eval x ≠ 0 := by
      intro hz
      exact axes_not_both_zero (hs d hd) hx ⟨by rwa [hde], hdo⟩
    have h := nonneg d hd
    rw [hde, hdo, mul_zero, add_zero] at h
    exact lt_of_le_of_ne h (mul_ne_zero hP hE).symm

/-- The two channels of the actual corner picked by a reference cell. -/
def selectedEvenChannel (r : ℕ) : Fin 6 := if quadrantEvenNegative r then 2 else 0

def selectedOddChannel (r : ℕ) : Fin 6 := if quadrantOddNegative r then 5 else 3

theorem sourceAxis_selected_even (K : Box 7) (r : ℕ) :
    sourceAxis K (selectedEvenChannel r) = evenEnd K (quadrantEvenNegative r) := by
  unfold selectedEvenChannel
  cases h : quadrantEvenNegative r <;> rfl

theorem sourceAxis_selected_odd (K : Box 7) (r : ℕ) :
    sourceAxis K (selectedOddChannel r) = oddEnd K (quadrantOddNegative r) := by
  unfold selectedOddChannel
  cases h : quadrantOddNegative r <;> rfl

/-- Both actual source axes in a positive contact row are nonzero. -/
theorem FiniteContactWitness.source_axes_ne_zero {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) {i : Fin 8}
    (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    let x := (T.frequency i) ^ 2
    (evenAxis (T.denominator i)).eval x ≠ 0 ∧ (oddAxis (T.denominator i)).eval x ≠ 0 := by
  have hw := (T.physical i hi).1
  have hh := (T.physical i hi).2.2.1
  have hk : T.height i ≠ 0 := by
    intro hz
    rw [hz, mul_zero, mul_zero] at hh
    exact (lt_irrefl 0) hh
  obtain ⟨hF, hG, _, hE, hO⟩ := T.corner_axes hs hf D hi
  change (evenAxis (T.denominator i)).eval ((T.frequency i) ^ 2) ≠ 0 ∧
    (oddAxis (T.denominator i)).eval ((T.frequency i) ^ 2) ≠ 0
  rw [hE, hO]
  exact ⟨mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sq_pos_of_pos hw).ne') hG) hk,
    mul_ne_zero hF hk⟩

/-- An event shared by a contact and a physical root cannot use either
of the selected corner's two channels. -/
theorem FiniteContactWitness.shared_contact_unselected {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {i : Fin 8}
    (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) (j : Fin 18)
    (he : sourceRootEvents K hs j = (T.frequency i) ^ 2) :
    let r := phaseCell (B.angle (T.frequency i))
    sourceChannelAt j ≠ selectedEvenChannel r ∧ sourceChannelAt j ≠ selectedOddChannel r := by
  have hzero := sourceRootEvents_channel_zero hs j
  rw [he] at hzero
  have hcorner := T.phase_corner hs hf D B hi
  have ⟨hE, hO⟩ := T.source_axes_ne_zero hs hf D hi
  rw [hcorner, evenAxis_parityCorner] at hE
  rw [hcorner, oddAxis_parityCorner] at hO
  constructor
  · intro h
    rw [h, sourceAxis_selected_even] at hzero
    exact hE hzero
  · intro h
    rw [h, sourceAxis_selected_odd] at hzero
    exact hO hzero

/-- The sorted trace keeps every actual root and contact location,
combining equal locations into one event. -/
def physicalTrace {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (B : ReferencePhase b) (T : FiniteContactWitness K b) : Finset ℝ :=
  Finset.univ.image B.rootEvent ∪ Finset.univ.image (sourceRootEvents K hs) ∪
    (finiteContactIndices b).image (fun i ↦ (T.frequency i) ^ 2)

theorem physicalTrace_pos {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (B : ReferencePhase b) (T : FiniteContactWitness K b) {x : ℝ}
    (hx : x ∈ physicalTrace hs B T) : 0 < x := by
  rcases Finset.mem_union.mp hx with h | h
  · rcases Finset.mem_union.mp h with hr | hs'
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact B.rootEvent_pos i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs'
      exact sourceRootEvents_pos hs i
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact sq_pos_of_pos (T.physical i hi).1

/-- At most 32 distinct positive locations occur, including all the
eighteen physical roots and any simultaneous events only once. -/
theorem physicalTrace_card_le {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (B : ReferencePhase b) (T : FiniteContactWitness K b) (hb : b.natDegree ≤ 7) :
    (physicalTrace hs B T).card ≤ 32 := by
  have hcore := B.core_degree
  have hrc : B.rootCount ≤ 6 := by unfold ReferencePhase.rootCount; omega
  have h₁ := Finset.card_image_le (f := B.rootEvent) (s := Finset.univ)
  have h₂ := Finset.card_image_le (f := sourceRootEvents K hs) (s := Finset.univ)
  have h₃ := Finset.card_image_le (f := fun i ↦ (T.frequency i) ^ 2) (s := finiteContactIndices b)
  have h₄ := Finset.card_le_univ (finiteContactIndices b)
  simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂ h₄
  unfold physicalTrace
  exact (Finset.card_union_le ..).trans (by
    have hh := Finset.card_union_le (Finset.univ.image B.rootEvent)
      (Finset.univ.image (sourceRootEvents K hs))
    omega)

/-- A true positive contact cannot coincide with any positive reference root. -/
theorem FiniteContactWitness.contact_ne_reference_root {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) (j : Fin B.rootCount) :
    (T.frequency i) ^ 2 ≠ B.rootEvent j := by
  have hc := (T.phase_cells hs hf D B hi).1
  have ⟨hl, hh⟩ := B.rootEvent_compare j (T.physical i hi).1 hc
  rcases le_or_gt (B.rootLevel j) (phaseCell (B.angle (T.frequency i))) with h | h
  · exact (hl.mpr h).ne'
  · exact (hh.mpr h).ne

/-- Each distinct real event has exactly one of the five permitted
patterns of membership in the three event families. -/
theorem physicalTrace_event_pattern {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {x : ℝ} (hx : x ∈ physicalTrace hs B T) :
    let R := ∃ i, B.rootEvent i = x
    let S := ∃ i, sourceRootEvents K hs i = x
    let C := ∃ i ∈ finiteContactIndices (numeratorPoly D.weak), (T.frequency i) ^ 2 = x
    (R ∧ ¬ S ∧ ¬ C) ∨ (¬ R ∧ S ∧ ¬ C) ∨ (¬ R ∧ ¬ S ∧ C) ∨
      (R ∧ S ∧ ¬ C) ∨ (¬ R ∧ S ∧ C) := by
  classical
  let R := ∃ i, B.rootEvent i = x
  let S := ∃ i, sourceRootEvents K hs i = x
  let C := ∃ i ∈ finiteContactIndices (numeratorPoly D.weak), (T.frequency i) ^ 2 = x
  have hnot (hr : R) (hc : C) : False := by
    obtain ⟨j, hj⟩ := hr
    obtain ⟨i, hi, he⟩ := hc
    exact (T.contact_ne_reference_root hs hf D B hi j) (he.trans hj.symm)
  have hevents : R ∨ S ∨ C := by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨i, hi⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        exact Or.inr (Or.inl ⟨i, hi⟩)
    · exact Or.inr (Or.inr (Finset.mem_image.mp h))
  change (R ∧ ¬ S ∧ ¬ C) ∨ (¬ R ∧ S ∧ ¬ C) ∨ (¬ R ∧ ¬ S ∧ C) ∨
    (R ∧ S ∧ ¬ C) ∨ (¬ R ∧ S ∧ C)
  by_cases hr : R
  · have hc : ¬ C := hnot hr
    by_cases hs' : S
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hs', hc⟩)))
    · exact Or.inl ⟨hr, hs', hc⟩
  · by_cases hs' : S
    · by_cases hc : C
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, hs', hc⟩)))
      · exact Or.inr (Or.inl ⟨hr, hs', hc⟩)
    · rcases hevents with h | h | hc
      · exact (hr h).elim
      · exact (hs' h).elim
      · exact Or.inr (Or.inr (Or.inl ⟨hr, hs', hc⟩))

/-- The increasing enumeration of distinct real event locations. -/
def physicalTraceOrder {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (B : ReferencePhase b) (T : FiniteContactWitness K b) :
    Fin (physicalTrace hs B T).card ↪o ℝ :=
  (physicalTrace hs B T).orderEmbOfFin rfl

end

end SPR.N7
