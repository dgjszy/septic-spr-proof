import SPR.N7.ComparisonAxes

/-!
# The continuous phase of the surviving weak references

A reference is a positive multiple of a monic Hurwitz polynomial,
with a shift of one quadrant if it has an origin factor. Weakness
keeps the source-reference phase difference in one closed half-turn.
Consequently the sign of a physical contact height determines which
adjacent quadrant contains its actual source.
-/

namespace SPR.N7

open Polynomial Complex Set Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

/-- The Hurwitz core and positive normalization of an actual weak reference. -/
structure ReferencePhase (b : ℝ[X]) where
  core : ℝ[X]
  scale : ℝ
  origin : Bool
  monic : core.Monic
  hurwitz : IsHurwitz core
  scale_pos : 0 < scale
  hasOrigin : origin = true ↔ b.coeff 0 = 0
  factor : b = C scale * (if origin then X * core else core)

private theorem normalize_hurwitz {b : ℝ[X]} (h : IsHurwitz b)
    (hl : 0 < b.leadingCoeff) :
    ∃ c : ℝ[X], c.Monic ∧ IsHurwitz c ∧ b = C b.leadingCoeff * c := by
  let c := C b.leadingCoeff⁻¹ * b
  have hc : c.Monic := by
    unfold c Monic
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl.ne']
  have hh : IsHurwitz c := by
    intro z hz
    simp only [IsRoot, c, Polynomial.map_mul, map_C, eval_mul, eval_C] at hz
    have hscale : ((b.leadingCoeff⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero hl.ne'
    exact h z ((mul_eq_zero.mp hz).resolve_left hscale)
  refine ⟨c, hc, hh, ?_⟩
  dsimp only [c]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl.ne', C_1, one_mul]

/-- The three surviving reference types all give an actual phase lift. -/
theorem exists_referencePhase {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) : Nonempty (ReferencePhase (numeratorPoly D.weak)) := by
  let b := numeratorPoly D.weak
  have hl : 0 < b.leadingCoeff := (weakReference_properties hs D).2.2.1
  have hnorm (hb : IsHurwitz b) (hzero : b.coeff 0 ≠ 0) :
      Nonempty (ReferencePhase b) := by
    obtain ⟨c, hc, hh, hfactor⟩ := normalize_hurwitz hb hl
    exact ⟨⟨c, b.leadingCoeff, false, hc, hh, hl, by simp [hzero], hfactor⟩⟩
  rcases weakReference_remaining_types hs hf D with h | h | h
  · exact hnorm h.2.2 h.2.1
  · exact hnorm h.2.2 h.2.1
  · obtain ⟨_, hzero, c, k, hc, _, hh, hk, hfactor⟩ := h
    exact ⟨⟨c, k, true, hc, hh, hk, by simp [hzero], hfactor⟩⟩

/-- The continuous phase of the reference with the positive-frequency
origin factor reading as a constant shift of one quadrant. -/
def ReferencePhase.angle {b : ℝ[X]} (B : ReferencePhase b) (w : ℝ) : ℝ :=
  rootPhase B.core w + (if B.origin then Real.pi / 2 else 0)

/-- The positive amplitude, including the magnitude of the origin factor. -/
def ReferencePhase.amplitude {b : ℝ[X]} (B : ReferencePhase b) (w : ℝ) : ℝ :=
  B.scale * (if B.origin then w else 1) * rootAmplitude B.core w

theorem ReferencePhase.amplitude_pos {b : ℝ[X]} (B : ReferencePhase b)
    {w : ℝ} (hw : 0 < w) : 0 < B.amplitude w := by
  unfold ReferencePhase.amplitude
  exact mul_pos (mul_pos B.scale_pos (by split <;> positivity))
    (rootAmplitude_pos B.hurwitz w)

theorem ReferencePhase.angle_continuous {b : ℝ[X]} (B : ReferencePhase b) :
    Continuous B.angle := (rootPhase_continuous B.hurwitz).add continuous_const

/-- On the positive imaginary axis the reference uses exactly its real phase
lift, with no residual sign or change in the numerator. -/
theorem ReferencePhase.value {b : ℝ[X]} (B : ReferencePhase b) (w : ℝ) :
    Segment.value b (axis w) =
      (B.amplitude w : ℂ) * Complex.exp ((B.angle w : ℂ) * I) := by
  have hphase := value_phase B.hurwitz B.monic w
  conv_lhs => rw [B.factor]
  cases horigin : B.origin
  · simp only [horigin, Bool.false_eq_true, if_false, Segment.value_mul, Segment.value_C,
      ReferencePhase.amplitude, mul_one, ReferencePhase.angle, add_zero, axis]
    rw [hphase]
    push_cast
    ring
  · simp only [horigin, if_true, Segment.value_mul, Segment.value_C,
      ReferencePhase.amplitude, ReferencePhase.angle, axis]
    rw [hphase]
    have hX : Segment.value (X : ℝ[X]) (I * (w : ℂ)) = I * (w : ℂ) := by
      simp [Segment.value]
    rw [hX]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    ring

private theorem div_phase {u v : ℂ} {r s A B : ℝ}
    (hu : u = (r : ℂ) * Complex.exp ((A : ℂ) * I))
    (hv : v = (s : ℂ) * Complex.exp ((B : ℂ) * I)) :
    u / v = ((r / s : ℝ) : ℂ) * Complex.exp (((A - B : ℝ) : ℂ) * I) := by
  rw [hu, hv, mul_div_mul_comm]
  push_cast
  rw [sub_mul, Complex.exp_sub]

private theorem cos_gap_le_pi_div_two {f : ℝ → ℝ} (hc : Continuous f)
    (h0 : f 0 ≤ Real.pi / 2) (hn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos (f u))
    {w : ℝ} (hw : 0 ≤ w) : f w ≤ Real.pi / 2 := by
  by_contra! hbad
  let y := (Real.pi / 2 + min (f w) Real.pi) / 2
  have hp := Real.pi_pos
  have hmin : Real.pi / 2 < min (f w) Real.pi := lt_min hbad (half_lt_self hp)
  have hmid : Real.pi / 2 < y := by dsimp [y]; linarith
  have hyw : y ≤ f w := by
    dsimp [y]
    linarith only [hmin, min_le_left (f w) Real.pi]
  have hyp : y < Real.pi + Real.pi / 2 := by
    dsimp [y]
    linarith only [hp, min_le_right (f w) Real.pi]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hw hc.continuousOn
    (show y ∈ Icc (f 0) (f w) from ⟨h0.trans hmid.le, hyw⟩)
  exact (Real.cos_neg_of_pi_div_two_lt_of_lt hmid hyp).not_ge (he ▸ hn t ht.1)

/-- A globally weak ratio cannot wind into another positive-real phase
interval. The bound includes both physical orientations at an actual contact. -/
theorem ReferencePhase.gap_mem {b a : ℝ[X]} (B : ReferencePhase b)
    (ha : a.Monic) (hs : IsHurwitz a) (hwk : ∀ w : ℝ, 0 ≤ ratioRe a b w)
    {w : ℝ} (hw : 0 ≤ w) :
    rootPhase a w - B.angle w ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  let f (u : ℝ) := rootPhase a u - B.angle u
  have hc : Continuous f := (rootPhase_continuous hs).sub B.angle_continuous
  have h0 : f 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    simp only [f, ReferencePhase.angle, rootPhase_zero, zero_add, zero_sub, mem_Icc]
    split <;> constructor <;> linarith [Real.pi_pos]
  have hnonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ Real.cos (f u) := by
    rcases eq_or_lt_of_le hu with hz | hu'
    · rw [← hz]
      exact Real.cos_nonneg_of_mem_Icc h0
    · have hva : Segment.value a (axis u) = _ := value_phase hs ha u
      have hratio := div_phase (B.value u) hva
      have h := hwk u
      change 0 ≤ (Segment.value b (axis u) / Segment.value a (axis u)).re at h
      rw [hratio, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        show B.angle u - rootPhase a u = -f u by simp [f], Real.cos_neg] at h
      exact nonneg_of_mul_nonneg_right h (div_pos (B.amplitude_pos hu') (rootAmplitude_pos hs u))
  have hu := cos_gap_le_pi_div_two hc h0.2 hnonneg hw
  have hl := cos_gap_le_pi_div_two hc.neg (by have := h0.1; linarith)
    (fun u hu ↦ by simpa only [Real.cos_neg] using hnonneg u hu) hw
  exact ⟨by change -(Real.pi / 2) ≤ f w; linarith, hu⟩

/-- At a positive contact the source angle is exactly one quadrant above
or below the reference, according to the sign of the physical height. -/
theorem ReferencePhase.contact_gap {b a : ℝ[X]} (B : ReferencePhase b)
    (ha : a.Monic) (hs : IsHurwitz a) (hwk : ∀ w : ℝ, 0 ≤ ratioRe a b w)
    {w k : ℝ} (hw : 0 < w)
    (hrow : Segment.value a (axis w) = axis w * (k : ℂ) * Segment.value b (axis w)) :
    rootPhase a w - B.angle w = if 0 < k then Real.pi / 2 else -(Real.pi / 2) := by
  let u := rootPhase a w - B.angle w
  have hgap : u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := B.gap_mem ha hs hwk hw.le
  have hbn : Segment.value b (axis w) ≠ 0 := by
    rw [B.value]
    exact mul_ne_zero (by exact_mod_cast (B.amplitude_pos hw).ne') (exp_ne_zero _)
  have hva : Segment.value a (axis w) = _ := value_phase hs ha w
  have hratio := div_phase hva (B.value w)
  have hpos : 0 < rootAmplitude a w / B.amplitude w :=
    div_pos (rootAmplitude_pos hs w) (B.amplitude_pos hw)
  have hI : axis w * (k : ℂ) = ((w * k : ℝ) : ℂ) * I := by
    unfold axis
    push_cast
    ring
  rw [hrow, mul_div_cancel_right₀ _ hbn, hI] at hratio
  have hr := congrArg Complex.re hratio
  simp only [Complex.re_ofReal_mul, I_re, mul_zero, Complex.exp_ofReal_mul_I_re] at hr
  change 0 = (rootAmplitude a w / B.amplitude w) * Real.cos u at hr
  have hz := (mul_eq_zero.mp hr.symm).resolve_left hpos.ne'
  have hi := congrArg Complex.im hratio
  simp only [Complex.im_ofReal_mul, I_im, mul_one, Complex.exp_ofReal_mul_I_im] at hi
  change w * k = (rootAmplitude a w / B.amplitude w) * Real.sin u at hi
  rcases eq_or_lt_of_le hgap.1 with hl | hl
  · have hl' : u = -(Real.pi / 2) := hl.symm
    rw [hl', Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at hi
    have hk : k < 0 := lt_of_mul_lt_mul_left (by rw [mul_zero, hi]; linarith) hw.le
    exact hl'.trans (if_neg hk.not_gt).symm
  rcases eq_or_lt_of_le hgap.2 with hu | hu
  · rw [hu, Real.sin_pi_div_two, mul_one] at hi
    have hk := pos_of_mul_pos_right (hi.symm ▸ hpos) hw.le
    exact hu.trans (if_pos hk).symm
  · exact ((Real.cos_pos_of_mem_Ioo ⟨hl, hu⟩).ne' hz).elim

/-- The actual canonical contact has the one-quadrant phase difference. -/
theorem FiniteContactWitness.phase_gap {K : Box 7} (hs : K.Stable)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    rootPhase (T.denominator i) (T.frequency i) - B.angle (T.frequency i) =
      if 0 < T.height i then Real.pi / 2 else -(Real.pi / 2) := by
  have hweak := (weakReference_properties hs D).2.2.2.1
  have hphys := T.physical i hi
  exact B.contact_gap (T.member i).1 (hs _ (T.member i))
    (hweak _ (T.member i)) hphys.1 hphys.2.2.2

end

end SPR.N7
