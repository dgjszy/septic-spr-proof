import SPR.N7.BoxCorners
import SPR.N7.ProperZeroContact
import SPR.General.RadiusBound.AxisRoots

/-!
# Physical spectra in the proper-zero branch

A normalized reference is (s c(s)) with (c) of degree five.
The physical pairing is its squared frequency times a polynomial of
degree at most five. Each positive contact reads the two minimizing
parity ends of the actual ordinary box.
-/

namespace SPR.N7

open Polynomial Set Complex SPR.General SPR.General.RadiusBound

noncomputable section

/-- The common weak reference and actual box hypotheses of the proper-zero branch. -/
structure ProperZeroReference (K : Box 7) (c : ℝ[X]) : Prop where
  stable : K.Stable
  failed : ¬ K.HasSPR
  monic : c.Monic
  degree : c.natDegree = 5
  hurwitz : IsHurwitz c
  weak : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a (X * c) w

/-- The reduced spectrum obtained by removing the squared-frequency factor. -/
def properZeroSpectrum (c a : ℝ[X]) : ℝ[X] :=
  evenAxis c * oddAxis a - oddAxis c * evenAxis a

theorem properZeroSpectrum_degree_le {c a : ℝ[X]} (hc : c.natDegree ≤ 5)
    (ha : a.natDegree ≤ 7) : (properZeroSpectrum c a).natDegree ≤ 5 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le
    ((natDegree_mul_le ..).trans
      (Nat.add_le_add (evenAxis_degree_le hc) (oddAxis_degree_le ha)))
    ((natDegree_mul_le ..).trans
      (Nat.add_le_add (oddAxis_degree_le hc) (evenAxis_degree_le ha)))

theorem pairing_properZeroSpectrum (c a : ℝ[X]) (w : ℝ) :
    Segment.pairing a (X * c) w = w ^ 2 * (properZeroSpectrum c a).eval (w ^ 2) := by
  rw [pairing_axes, evenAxis_X_mul, oddAxis_X_mul]
  simp only [properZeroSpectrum, eval_mul, eval_sub, eval_neg, eval_X]
  ring

private theorem ProperZeroReference.axis_root_strict {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) {w : ℝ} (hw : w ≠ 0)
    (hr : (evenAxis c).eval (w ^ 2) = 0 ∨ (oddAxis c).eval (w ^ 2) = 0) :
    0 < (properZeroSpectrum c a).eval (w ^ 2) := by
  obtain ⟨⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩⟩ := active_parity_widths_of_failure h.stable h.failed
  have hb : X * c ≠ 0 := mul_ne_zero X_ne_zero h.monic.ne_zero
  have hdegree : (X * c).natDegree = 6 := by
    rw [natDegree_mul X_ne_zero h.monic.ne_zero, natDegree_X, h.degree]
  have hroot : (evenAxis (X * c)).eval (w ^ 2) = 0 ∨ (oddAxis (X * c)).eval (w ^ 2) = 0 := by
    rw [evenAxis_X_mul, oddAxis_X_mul, eval_mul]
    exact hr.elim Or.inr (fun hk ↦ Or.inl (by rw [hk, mul_zero]))
  have hp := weak_pairing_pos_at_axis_root h.stable ha hb
    (by rw [hdegree]; decide) (by rw [hdegree]; decide) h.weak
    ⟨i, hi, sub_pos.mp hwi⟩ ⟨j, hj, sub_pos.mp hwj⟩ hw hroot
  rw [pairing_properZeroSpectrum] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- A real parity root of the normalized reference is a strict point for
every actual spectrum when the squared frequency is positive. -/
theorem ProperZeroReference.spectrum_pos_at_axis_root {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) {x : ℝ} (hx : 0 < x)
    (hr : (evenAxis c).eval x = 0 ∨ (oddAxis c).eval x = 0) :
    0 < (properZeroSpectrum c a).eval x := by
  have hs := Real.sq_sqrt hx.le
  have hw : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  simpa only [hs] using h.axis_root_strict ha hw (by rwa [hs])

/-- The weak pairing forces a nonnegative reduced spectrum on the full
closed positive half-axis. -/
theorem ProperZeroReference.spectrum_nonneg {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (properZeroSpectrum c a).eval x := by
  let S : Set ℝ := {x | 0 ≤ (properZeroSpectrum c a).eval x}
  have hS : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have hinc : Ioi (0 : ℝ) ⊆ S := by
    intro z hz
    have hz' : 0 < z := hz
    have hn := h.weak a ha (Real.sqrt z)
    change 0 ≤ (Segment.value (X * c) (axis (Real.sqrt z)) /
      Segment.value a (axis (Real.sqrt z))).re at hn
    rw [axis, Segment.real_ratio, pairing_properZeroSpectrum, Real.sq_sqrt hz'.le] at hn
    have hd := normSq_pos.mpr (Segment.value_ne_zero (h.stable a ha)
      (z := axis (Real.sqrt z)) (by simp [axis]))
    have hp := (le_div_iff₀ hd).mp hn
    exact nonneg_of_mul_nonneg_right (by simpa using hp) hz'
  have hcl : closure (Ioi (0 : ℝ)) ⊆ S := hS.closure_subset_iff.mpr hinc
  rw [closure_Ioi] at hcl
  exact hcl hx

/-- The reduced actual spectrum is nonzero, including at zero leading margin. -/
theorem ProperZeroReference.spectrum_ne_zero {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) : properZeroSpectrum c a ≠ 0 := by
  let R := axisRoots (n := 5) (by decide) h.monic h.degree h.hurwitz
  have hroot : (evenAxis c).eval (R.even 0) = 0 := by
    rw [R.even_factor, eval_mul, eval_prod]
    have hp : ∏ i, (X - C (R.even i) : ℝ[X]).eval (R.even 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (5 / 2)))
      simp
    rw [hp, mul_zero]
  have hp := h.spectrum_pos_at_axis_root ha (R.even_pos 0) (Or.inl hroot)
  intro hz
  rw [hz, eval_zero] at hp
  exact (lt_irrefl 0) hp

/-- Heights determine both physical denominator axes at the contact. -/
theorem properZero_height_axes {a c : ℝ[X]} {w l : ℝ} (hw : w ≠ 0)
    (h : Segment.value a (axis w) = (-l : ℝ) * Segment.value c (axis w)) :
    (evenAxis a).eval (w ^ 2) = -l * (evenAxis c).eval (w ^ 2) ∧
    (oddAxis a).eval (w ^ 2) = -l * (oddAxis c).eval (w ^ 2) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change (Segment.value a (Complex.I * (w : ℂ))).re = _ at hr
  change (Segment.value a (Complex.I * (w : ℂ))).im = _ at hi
  rw [Complex.re_ofReal_mul, axis, value_evenAxis, value_evenAxis] at hr
  rw [Complex.im_ofReal_mul, axis, value_oddAxis, value_oddAxis] at hi
  refine ⟨hr, (mul_left_cancel₀ hw) ?_⟩
  linear_combination hi

/-- Every positive selected contact is at both true parity ends, chosen by
the signs of the two reference axes. -/
theorem ProperZeroReference.contact_corner_axes {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) {w l : ℝ} (hw : 0 < w)
    (hl : Segment.value a (axis w) = (-l : ℝ) * Segment.value c (axis w)) :
    let x := w ^ 2
    let E := decide (0 < (oddAxis c).eval x)
    let O := decide ((evenAxis c).eval x < 0)
    (evenAxis c).eval x ≠ 0 ∧ (oddAxis c).eval x ≠ 0 ∧
    (evenAxis a).eval x = (evenEnd K E).eval x ∧
    (oddAxis a).eval x = (oddEnd K O).eval x ∧
    (properZeroSpectrum c (parityCorner K E O)).eval x = 0 := by
  dsimp only
  let x := w ^ 2
  let F := (evenAxis c).eval x
  let G := (oddAxis c).eval x
  let e := decide (0 < G)
  let o := decide (F < 0)
  have hx : 0 < x := sq_pos_of_pos hw
  obtain ⟨hE, hO⟩ := properZero_height_axes hw.ne' hl
  have hz : (properZeroSpectrum c a).eval x = 0 := by
    dsimp only [properZeroSpectrum, x]
    rw [eval_sub, eval_mul, eval_mul, hE, hO]
    ring
  have hF : F ≠ 0 := fun hF ↦
    (h.spectrum_pos_at_axis_root ha hx (Or.inl hF)).ne' hz
  have hG : G ≠ 0 := fun hG ↦
    (h.spectrum_pos_at_axis_root ha hx (Or.inr hG)).ne' hz
  obtain ⟨he₀, he₁, ho₀, ho₁⟩ := parityEnd_bounds ha hx.le
  have hEven : 0 ≤ G * ((evenEnd K e).eval x - (evenAxis a).eval x) := by
    by_cases hg : 0 < G
    · simpa only [e, decide_eq_true hg] using mul_nonneg hg.le (sub_nonneg.mpr he₁)
    · simpa only [e, decide_eq_false_iff_not.mpr hg] using
        mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hg) (sub_nonpos.mpr he₀)
  have hOdd : 0 ≤ F * ((oddAxis a).eval x - (oddEnd K o).eval x) := by
    by_cases hf : F < 0
    · simpa only [o, decide_eq_true hf] using
        mul_nonneg_of_nonpos_of_nonpos hf.le (sub_nonpos.mpr ho₁)
    · simpa only [o, decide_eq_false_iff_not.mpr hf] using
        mul_nonneg (le_of_not_gt hf) (sub_nonneg.mpr ho₀)
  have hp := h.spectrum_nonneg (parityCorner_mem K e o) hx.le
  have hp' : 0 ≤ F * (oddEnd K o).eval x - G * (evenEnd K e).eval x := by
    simpa only [properZeroSpectrum, eval_sub, eval_mul, evenAxis_parityCorner,
      oddAxis_parityCorner, F, G] using hp
  have ha' : F * (oddAxis a).eval x - G * (evenAxis a).eval x = 0 := by
    simpa only [properZeroSpectrum, eval_sub, eval_mul, F, G] using hz
  have heq : (evenAxis a).eval x = (evenEnd K e).eval x := by
    have heq₀ : G * ((evenEnd K e).eval x - (evenAxis a).eval x) = 0 := by
      linarith [hEven, hOdd, hp', ha']
    exact (sub_eq_zero.mp ((mul_eq_zero.mp heq₀).resolve_left hG)).symm
  have hoq : (oddAxis a).eval x = (oddEnd K o).eval x := by
    have hoq₀ : F * ((oddAxis a).eval x - (oddEnd K o).eval x) = 0 := by
      linarith [hEven, hOdd, hp', ha']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hoq₀).resolve_left hF)
  refine ⟨hF, hG, heq, hoq, ?_⟩
  change (properZeroSpectrum c (parityCorner K e o)).eval x = 0
  simpa only [properZeroSpectrum, eval_sub, eval_mul, evenAxis_parityCorner,
    oddAxis_parityCorner, ← heq, ← hoq, F, G] using ha'

end

end SPR.N7
