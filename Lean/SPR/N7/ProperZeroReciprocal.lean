import SPR.N7.ProperZeroSaturatedPencil
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reciprocal spectra of actual seven-degree corners

Reversing the reduced spectra and the odd denominator pencil preserves the
common pole identities and transports double contacts to reciprocal coordinates.
The data are obtained directly from the original box.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- Reflection evaluated at the inverse point clears the polynomial's
reciprocal denominator by the chosen power. -/
theorem eval_reflect_inverse {p : ℝ[X]} {k : ℕ} (hd : p.natDegree ≤ k)
    {x : ℝ} (hx : x ≠ 0) :
    (p.reflect k).eval x⁻¹ = x⁻¹ ^ k * p.eval x := by
  letI : Invertible x := invertibleOfNonzero hx
  have he : (p.reflect k).eval x⁻¹ * x ^ k = p.eval x := by
    simpa only [invOf_eq_inv, eval₂_id] using eval₂_reflect_mul_pow (RingHom.id ℝ) x k p hd
  calc
    _ = (p.reflect k).eval x⁻¹ * (x⁻¹ ^ k * x ^ k) := by
      rw [← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]
    _ = x⁻¹ ^ k * ((p.reflect k).eval x⁻¹ * x ^ k) := by ring
    _ = _ := by rw [he]

private theorem reflect_degree_le {p : ℝ[X]} {k : ℕ} (hd : p.natDegree ≤ k) :
    (p.reflect k).natDegree ≤ k :=
  natDegree_reflect_le.trans (max_le le_rfl hd)

private theorem reflect_nonneg {p : ℝ[X]} {k : ℕ} (hd : p.natDegree ≤ k)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (p.reflect k).eval x := by
  let S : Set ℝ := {y | 0 ≤ (p.reflect k).eval y}
  have hS : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have hi : Ioi (0 : ℝ) ⊆ S := by
    intro y hy
    have hy' : 0 < y := hy
    have h := eval_reflect_inverse hd (inv_ne_zero hy'.ne')
    rw [inv_inv] at h
    change 0 ≤ (p.reflect k).eval y
    rw [h]
    exact mul_nonneg (pow_nonneg hy'.le _) (hp _ (inv_nonneg.mpr hy'.le))
  have hc : closure (Ioi (0 : ℝ)) ⊆ S := hS.closure_subset_iff.mpr hi
  rw [closure_Ioi] at hc
  exact hc hx

/-- The negative reciprocal of the even reference axis, normalized in degree two. -/
def reciprocalOther (c : ℝ[X]) : ℝ[X] :=
  C (-(c.coeff 0)⁻¹) * (evenAxis c).reflect 2

/-- The degree-three reciprocal pencil at a physical odd end. -/
def reciprocalPencil (a : ℝ[X]) : ℝ[X] :=
  C (a.coeff 1)⁻¹ * (oddAxis a).reflect 3

/-- The reduced spectrum in the reciprocal squared-frequency coordinate. -/
def reciprocalSpectrum (c a : ℝ[X]) : ℝ[X] := (properZeroSpectrum c a).reflect 5

theorem ProperZeroReference.coeff_zero_pos {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) : 0 < c.coeff 0 :=
  Hurwitz.hurwitz_coeff_pos h.hurwitz (by rw [h.monic.leadingCoeff]; norm_num) 0 (Nat.zero_le _)

theorem ProperZeroReference.denominator_one_pos {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) : 0 < a.coeff 1 :=
  Hurwitz.hurwitz_coeff_pos (h.stable a ha) (by rw [ha.1.leadingCoeff]; norm_num) 1
    (by rw [ha.2.1]; decide)

theorem ProperZeroReference.even_eval_factored {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) (x : ℝ) :
    (evenAxis c).eval x = c.coeff 4 * ((x - h.poles.even 0) * (x - h.poles.even 1)) := by
  rw [h.even_factor, eval_C_mul, eval_nodeProduct, Fin.prod_univ_two]

theorem ProperZeroReference.odd_eval_factored {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) (x : ℝ) :
    (oddAxis c).eval x = (x - h.poles.odd 0) * (x - h.poles.odd 1) := by
  rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]

theorem ProperZeroReference.reciprocalOther_eval {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) {x : ℝ} (hx : x ≠ 0) :
    (reciprocalOther c).eval x⁻¹ = -(c.coeff 0)⁻¹ * (x⁻¹ ^ 2 * (evenAxis c).eval x) := by
  rw [reciprocalOther, eval_C_mul, eval_reflect_inverse (evenAxis_degree_le h.degree.le) hx]

theorem reciprocalPencil_eval {K : Box 7} {a : ℝ[X]} (ha : K.Contains a)
    {x : ℝ} (hx : x ≠ 0) :
    (reciprocalPencil a).eval x⁻¹ = (a.coeff 1)⁻¹ * (x⁻¹ ^ 3 * (oddAxis a).eval x) := by
  rw [reciprocalPencil, eval_C_mul, eval_reflect_inverse (oddAxis_degree_le ha.2.1.le) hx]

theorem ProperZeroReference.reciprocalSpectrum_eval {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) {x : ℝ} (hx : x ≠ 0) :
    (reciprocalSpectrum c a).eval x⁻¹ = x⁻¹ ^ 5 * (properZeroSpectrum c a).eval x :=
  eval_reflect_inverse (properZeroSpectrum_degree_le h.degree.le ha.2.1.le) hx

/-- The reciprocal odd pencil is monic cubic and its constant value is negative. -/
theorem ProperZeroReference.reciprocalPencil_properties {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) :
    (reciprocalPencil a).Monic ∧ (reciprocalPencil a).natDegree = 3 ∧
      (reciprocalPencil a).eval 0 < 0 := by
  have hpos := h.denominator_one_pos ha
  have hl : (reciprocalPencil a).coeff 3 = 1 := by
    rw [reciprocalPencil, coeff_C_mul, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_oddAxis]
    simpa only [pow_zero, one_mul, mul_zero, zero_add] using inv_mul_cancel₀ hpos.ne'
  have hd : (reciprocalPencil a).natDegree = 3 := by
    have hord : (oddAxis a).natDegree ≤ 3 := oddAxis_degree_le ha.2.1.le
    apply le_antisymm ((natDegree_C_mul_le _ _).trans (reflect_degree_le hord))
    exact le_natDegree_of_ne_zero (show (reciprocalPencil a).coeff 3 ≠ 0 by
      rw [hl]; exact one_ne_zero)
  have h7 : a.coeff 7 = 1 := (congrArg a.coeff ha.2.1.symm).trans ha.1.leadingCoeff
  refine ⟨by rw [Monic, leadingCoeff, hd, hl], hd, ?_⟩
  rw [← coeff_zero_eq_eval_zero, reciprocalPencil, coeff_C_mul, coeff_reflect,
    revAt_zero, coeff_oddAxis]
  norm_num [h7, hpos]

/-- Two reflected actual corners with the same odd end have the common pole data
required by the two saturation obstructions. -/
theorem ProperZeroReference.reciprocal_data {K : Box 7} {c a b : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) (hb : K.Contains b)
    (hab : oddAxis a = oddAxis b) :
    SaturatedPencilData (h.poles.odd 1)⁻¹ (h.poles.odd 0)⁻¹
      (reciprocalOther c) (reciprocalPencil b)
      (reciprocalSpectrum c a) (reciprocalSpectrum c b) (c.coeff 0 * b.coeff 1) := by
  have hcap := h.coeff_zero_pos
  have hbp := h.denominator_one_pos hb
  have hd : (evenAxis c).natDegree ≤ 2 := evenAxis_degree_le h.degree.le
  have hpa := properZeroSpectrum_degree_le h.degree.le ha.2.1.le
  have hpb := properZeroSpectrum_degree_le h.degree.le hb.2.1.le
  have hroot (z : ℝ) (hz : z ∈ ({(h.poles.odd 1)⁻¹, (h.poles.odd 0)⁻¹} : Set ℝ)) :
      ∃ x : ℝ, 0 < x ∧ z = x⁻¹ ∧ (oddAxis c).eval x = 0 := by
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · exact ⟨h.poles.odd 1, h.poles.odd_pos 1, hz, by rw [h.odd_eval_factored]; simp⟩
    · exact ⟨h.poles.odd 0, h.poles.odd_pos 0, Set.mem_singleton_iff.mp hz,
        by rw [h.odd_eval_factored]; simp⟩
  refine ⟨(natDegree_C_mul_le _ _).trans (reflect_degree_le hd), ?_, mul_pos hcap hbp,
    fun hz ↦ h.spectrum_ne_zero ha (reflect_eq_zero_iff.mp hz), reflect_degree_le hpa,
    fun _ hx ↦ reflect_nonneg hpa (fun _ hy ↦ h.spectrum_nonneg ha hy) hx,
    fun hz ↦ h.spectrum_ne_zero hb (reflect_eq_zero_iff.mp hz), reflect_degree_le hpb,
    fun _ hx ↦ reflect_nonneg hpb (fun _ hy ↦ h.spectrum_nonneg hb hy) hx, ?_, ?_⟩
  · rw [reciprocalOther, coeff_C_mul, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
      coeff_evenAxis, pow_zero, one_mul, neg_mul, inv_mul_cancel₀ hcap.ne']
  · intro z hz
    obtain ⟨x, hx, rfl, hxroot⟩ := hroot z hz
    rw [h.reciprocalSpectrum_eval ha hx.ne', h.reciprocalSpectrum_eval hb hx.ne']
    simp only [properZeroSpectrum, eval_sub, eval_mul, hxroot, zero_mul, sub_zero, hab]
  · intro z hz
    obtain ⟨x, hx, rfl, hxroot⟩ := hroot z hz
    rw [h.reciprocalOther_eval hx.ne', reciprocalPencil_eval hb hx.ne',
      h.reciprocalSpectrum_eval hb hx.ne']
    simp only [properZeroSpectrum, eval_sub, eval_mul, hxroot, zero_mul, sub_zero]
    field_simp [hcap.ne', hbp.ne', hx.ne']

/-- On either physical odd end, the sign of the reciprocal pencil at a contact
is the sign of the old odd axis multiplied by the negative old height. -/
theorem ProperZeroReference.reciprocalPencil_at_contact {K : Box 7} {c a A : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) (hA : K.Contains A) {w l : ℝ}
    (hw : 0 < w) (hl : Segment.value a (axis w) = (-l : ℝ) * Segment.value c (axis w))
    (haxis : oddAxis A = oddAxis
      (parityCorner K false (decide ((evenAxis c).eval (w ^ 2) < 0)))) :
    (reciprocalPencil A).eval (w ^ 2)⁻¹ =
      ((A.coeff 1)⁻¹ * ((w ^ 2)⁻¹ ^ 3)) * (-l * (oddAxis c).eval (w ^ 2)) := by
  obtain ⟨_, _, _, ho, _⟩ := h.contact_corner_axes ha hw hl
  rw [reciprocalPencil_eval hA (sq_pos_of_pos hw).ne', haxis, oddAxis_parityCorner,
    ← ho, (properZero_height_axes hw.ne' hl).2]
  ring

end

end SPR.N7
