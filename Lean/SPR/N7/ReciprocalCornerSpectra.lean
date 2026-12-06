import SPR.N7.InteriorCornerSpectra
import SPR.N7.PhysicalReversal
import SPR.N7.SepticAxisGeometry
import SPR.N7.TwoExchangeSpectra

/-!
# Reciprocal spectra of the original corners

The polynomial reflection is the same coefficient permutation on every
source. The new odd width is the reverse of the original even width, with
its cubic coefficient retained. Positive half-axis spectra and contact
zeros transform before any common rescaling of the two selected corners.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Reflect the entire cleared spectrum, using the same degree-seven reflection
for the denominator and the reference. -/
theorem pairingSpectrum_reflect_seven {a b : ℝ[X]} (ha : a.natDegree ≤ 7)
    (hb : b.natDegree ≤ 7) :
    pairingSpectrum 7 (a.reflect 7) (b.reflect 7) = (pairingSpectrum 7 a b).reflect 7 := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro x hx
  have hx' : 0 < x := hx
  change (pairingSpectrum 7 (a.reflect 7) (b.reflect 7)).eval x = _
  rw [pairingSpectrum_reflect_seven_eval ha hb hx']
  simpa only [inv_inv] using
    (eval_reflect_inverse (pairingSpectrum_degree_le 7 a b) (inv_ne_zero hx'.ne')).symm

/-- Nonnegativity and the two positive endpoint coefficients survive spectral reflection. -/
theorem reflected_septic_spectrum_shape {S : ℝ[X]} (hm : S.Monic) (hd : S.natDegree = 7)
    (hzero : 0 < S.eval 0) (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ S.eval x) :
    (S.reflect 7).natDegree = 7 ∧ 0 < (S.reflect 7).leadingCoeff ∧ 0 < (S.reflect 7).eval 0 ∧
      ∀ x : ℝ, 0 ≤ x → 0 ≤ (S.reflect 7).eval x := by
  have ht : (S.reflect 7).coeff 7 = S.eval 0 := by
    rw [coeff_reflect, show revAt 7 7 = 0 by rfl, coeff_zero_eq_eval_zero]
  have hdeg : (S.reflect 7).natDegree = 7 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reflect_le.trans (max_le le_rfl hd.le))
      (ht.trans_ne hzero.ne')
  have h₀ : (S.reflect 7).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, ← hd, coeff_natDegree, hm.leadingCoeff]
  refine ⟨hdeg, ?_, h₀ ▸ zero_lt_one, ?_⟩
  · rw [← coeff_natDegree, hdeg, ht]
    exact hzero
  · intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx
    · rw [h₀]; exact zero_le_one
    · have he := eval_reflect_inverse (k := 7) hd.le (inv_ne_zero hx.ne')
      rw [inv_inv] at he
      rw [he]
      exact mul_nonneg (pow_nonneg hx.le _) (hn _ (inv_nonneg.mpr hx.le))

private theorem reflect_sub_real (n : ℕ) (p q : ℝ[X]) :
    (p - q).reflect n = p.reflect n - q.reflect n := by
  ext i
  simp only [coeff_reflect, coeff_sub]

private theorem reflect_linear_factor (r : ℝ) : (C r - X).reflect 1 = C r * X - 1 := by
  simp [reflect_sub_real]

private theorem linear_factor_degree (r : ℝ) : (C r - X).natDegree ≤ 1 := by
  compute_degree <;> norm_num

/-- Reflecting a normalized cubic replaces each root by its reciprocal and
retains one common scalar, the product of the original roots. -/
theorem neg_reflect_sourceTriple {r s u : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    -(sourceTriple r s u).reflect 3 = C (r * s * u) * sourceTriple u⁻¹ s⁻¹ r⁻¹ := by
  have hd := natDegree_mul_le.trans (add_le_add (linear_factor_degree r) (linear_factor_degree s))
  rw [sourceTriple, show (3 : ℕ) = (1 + 1) + 1 by decide,
    reflect_mul _ _ hd (linear_factor_degree u),
    reflect_mul _ _ (linear_factor_degree r) (linear_factor_degree s),
    reflect_linear_factor, reflect_linear_factor, reflect_linear_factor]
  have hflip (r : ℝ) (hr : r ≠ 0) : C r * X - 1 = -(C r * (C r⁻¹ - X)) := by
    rw [mul_sub, ← C_mul, mul_inv_cancel₀ hr, map_one]
    ring
  rw [hflip r hr, hflip s hs, hflip u hu, sourceTriple, C_mul, C_mul]
  ring

/-- Coefficient reversal of the ordinary even width. In the reciprocal
coordinate it is the full odd width, including its cubic coefficient. -/
def reciprocalOddWidth (K : Box 7) : ℝ[X] := (evenWidth K).reflect 3

private theorem evenWidth_degree_three (K : Box 7) : (evenWidth K).natDegree ≤ 3 := by
  unfold evenWidth
  compute_degree

theorem reciprocalOddWidth_degree (K : Box 7) : (reciprocalOddWidth K).natDegree ≤ 3 := by
  exact natDegree_reflect_le.trans (max_le le_rfl (evenWidth_degree_three K))

theorem reciprocalOddWidth_coeff_nonneg (K : Box 7) (i : ℕ) : 0 ≤ (reciprocalOddWidth K).coeff i := by
  rw [reciprocalOddWidth, coeff_reflect]
  simp only [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  have h₀ := width_nonneg K 0
  have h₂ := width_nonneg K 2
  have h₄ := width_nonneg K 4
  have h₆ := width_nonneg K 6
  split_ifs <;> positivity

/-- The reflected full width remains positive on the positive half-axis of a failed box. -/
theorem reciprocalOddWidth_pos {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) {t : ℝ} (ht : 0 < t) :
    0 < (reciprocalOddWidth K).eval t := by
  have h := eval_reflect_inverse (evenWidth_degree_three K) (inv_ne_zero ht.ne')
  rw [inv_inv] at h
  rw [reciprocalOddWidth, h]
  exact mul_pos (pow_pos ht 3) (parity_widths_pos hs hf (inv_pos.mpr ht)).1

/-- The reflected corners that originally share the lower odd axis share
their even axis. Their odd-axis difference is the same full reversed width. -/
theorem reciprocal_corner_axes (K : Box 7) :
    let H := (parityCorner K false false).reflect 7
    let L := (parityCorner K true false).reflect 7
    evenAxis H = evenAxis L ∧ oddAxis H - oddAxis L = reciprocalOddWidth K := by
  obtain ⟨hHe, hHo⟩ := axes_reflect_seven (parityCorner_mem K false false).2.1.le
  obtain ⟨hLe, hLo⟩ := axes_reflect_seven (parityCorner_mem K true false).2.1.le
  refine ⟨by rw [hHe, hLe, oddAxis_parityCorner, oddAxis_parityCorner], ?_⟩
  rw [hHo, hLo, evenAxis_parityCorner, evenAxis_parityCorner, neg_sub_neg,
    ← reflect_sub_real, reciprocalOddWidth]
  congr 1
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).mono
  intro x _
  change (evenEnd K true - evenEnd K false).eval x = _
  rw [eval_sub, eval_evenEnd_sub_evenEnd]

/-- The width between the even axes of reciprocal corners with the same
reciprocal odd choice is the reflected original odd width. -/
def reciprocalEvenWidth (K : Box 7) : ℝ[X] := (oddWidth K).reflect 3

theorem reciprocalEvenWidth_pos {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) {t : ℝ} (ht : 0 < t) :
    0 < (reciprocalEvenWidth K).eval t := by
  have h := eval_reflect_inverse ((oddWidth_degree K).trans (by decide : 2 ≤ 3)) (inv_ne_zero ht.ne')
  rw [inv_inv] at h
  rw [reciprocalEvenWidth, h]
  exact mul_pos (pow_pos ht 3) (parity_widths_pos hs hf (inv_pos.mpr ht)).2

/-- The common original even choice becomes a common odd axis after reflection. -/
theorem reciprocal_corner_even_gap (K : Box 7) (e : Bool) :
    let H := (parityCorner K e false).reflect 7
    let N := (parityCorner K e true).reflect 7
    oddAxis H = oddAxis N ∧ evenAxis H - evenAxis N = reciprocalEvenWidth K := by
  obtain ⟨hHe, hHo⟩ := axes_reflect_seven (parityCorner_mem K e false).2.1.le
  obtain ⟨hNe, hNo⟩ := axes_reflect_seven (parityCorner_mem K e true).2.1.le
  refine ⟨by rw [hHo, hNo, evenAxis_parityCorner, evenAxis_parityCorner], ?_⟩
  rw [hHe, hNe, oddAxis_parityCorner, oddAxis_parityCorner, neg_sub_neg,
    ← reflect_sub_real, reciprocalEvenWidth]
  congr 1
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).mono
  intro x _
  change (oddEnd K true - oddEnd K false).eval x = _
  rw [eval_sub, eval_oddEnd_sub_oddEnd]

/-- The cleared septic pairing in its two actual parity components. -/
theorem septic_spectrum_axes_of_degree {a b : ℝ[X]} (ha : a.natDegree ≤ 7)
    (hb : b.natDegree ≤ 7) {t : ℝ} (ht : 0 ≤ t) :
    (pairingSpectrum 7 a b).eval t = (evenAxis b).eval t * (evenAxis a).eval t +
      t * (oddAxis b).eval t * (oddAxis a).eval t := by
  have h := pairingSpectrum_eval_frequency ha hb (Real.sqrt t)
  rwa [pairing_axes, Real.sq_sqrt ht] at h

/-- The original monic septic has an even triple scaled by its sixth coefficient
and a unit odd triple. -/
theorem septic_axes_as_triples {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) :
    let R := axisRoots (by decide) hm hd hs
    0 < a.coeff 6 ∧
      evenAxis a = C (a.coeff 6) * sourceTriple (R.even 0) (R.even 1) (R.even 2) ∧
      oddAxis a = sourceTriple (R.odd 0) (R.odd 1) (R.odd 2) := by
  let R := axisRoots (by decide) hm hd hs
  have horig : oddAxis a = sourceTriple (R.odd 0) (R.odd 1) (R.odd 2) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).mono
    intro x _
    change (oddAxis a).eval x = _
    rw [sourceTriple_eval]
    exact septic_odd_axis_eval hm hd hs x
  obtain ⟨h₆, heval⟩ := septic_even_axis_eval_scaled hm hd hs
  have heorig : evenAxis a = C (a.coeff 6) * sourceTriple (R.even 0) (R.even 1) (R.even 2) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).mono
    intro x _
    change (evenAxis a).eval x = _
    rw [eval_mul, eval_C, sourceTriple_eval]
    exact heval x
  exact ⟨h₆, heorig, horig⟩

/-- The reflected septic axes have reciprocal roots in reverse order.
The two positive scalars retain the unnormalized source coefficients. -/
theorem septic_reflected_axes_as_triples {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) :
    let R := axisRoots (by decide) hm hd hs
    let e := R.odd 0 * R.odd 1 * R.odd 2
    let o := a.coeff 6 * (R.even 0 * R.even 1 * R.even 2)
    0 < e ∧ 0 < o ∧
      evenAxis (a.reflect 7) = C e * sourceTriple (R.odd 2)⁻¹ (R.odd 1)⁻¹ (R.odd 0)⁻¹ ∧
      oddAxis (a.reflect 7) = C o * sourceTriple (R.even 2)⁻¹ (R.even 1)⁻¹ (R.even 0)⁻¹ := by
  let R := axisRoots (by decide) hm hd hs
  obtain ⟨h₆, heorig, horig⟩ := septic_axes_as_triples hm hd hs
  obtain ⟨he, ho⟩ := axes_reflect_seven hd.le
  refine ⟨mul_pos (mul_pos (R.odd_pos 0) (R.odd_pos 1)) (R.odd_pos 2),
    mul_pos h₆ (mul_pos (mul_pos (R.even_pos 0) (R.even_pos 1)) (R.even_pos 2)), ?_, ?_⟩
  · rw [he, horig, neg_reflect_sourceTriple (R.odd_pos 0).ne' (R.odd_pos 1).ne' (R.odd_pos 2).ne']
  · rw [ho, heorig, reflect_C_mul, neg_mul_eq_mul_neg,
      neg_reflect_sourceTriple (R.even_pos 0).ne' (R.even_pos 1).ne' (R.even_pos 2).ne',
      ← mul_assoc, ← C_mul]

/-- Reflection gives a full interlacing root chart for the same unnormalized
polynomial. The even and odd arrays swap and reverse under reciprocation. -/
def septicReflectedAxisRoots {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) : AxisRoots 7 (a.reflect 7) := by
  let R := axisRoots (by decide) hm hd hs
  let e (i : Fin 3) := (R.odd i.rev)⁻¹
  let o (i : Fin 3) := (R.even i.rev)⁻¹
  have inv_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x < y) : y⁻¹ < x⁻¹ :=
    (inv_lt_inv₀ hy hx).mpr h
  have revLE {i j : Fin 3} (h : i ≤ j) : j.rev ≤ i.rev := by simpa using h
  have revLT {i j : Fin 3} (h : i < j) : j.rev < i.rev := by simpa using h
  refine ⟨e, o, (fun i ↦ inv_pos.mpr (R.odd_pos i.rev)), (fun i ↦ inv_pos.mpr (R.even_pos i.rev)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact inv_lt (R.odd_pos j.rev) (R.odd_pos i.rev) (R.odd_order (revLT h))
  · intro i j h
    exact inv_lt (R.even_pos j.rev) (R.even_pos i.rev) (R.even_order (revLT h))
  · intro i j h
    exact inv_lt (R.even_pos j.rev) (R.odd_pos i.rev) (R.even_before_odd j.rev i.rev (revLE h))
  · intro j i h
    exact inv_lt (R.odd_pos i.rev) (R.even_pos j.rev) (R.odd_before_even i.rev j.rev (revLT h))
  · obtain ⟨_, _, he, _⟩ := septic_reflected_axes_as_triples hm hd hs
    change evenAxis (a.reflect 7) = C (R.odd 0 * R.odd 1 * R.odd 2) *
      sourceTriple (e 0) (e 1) (e 2) at he
    rw [he, leadingCoeff_mul, leadingCoeff_C]
    conv_lhs => rw [sourceTriple_factors, ← mul_assoc, ← C_mul]
    congr 1
  · obtain ⟨_, _, _, ho⟩ := septic_reflected_axes_as_triples hm hd hs
    change oddAxis (a.reflect 7) = C (a.coeff 6 * (R.even 0 * R.even 1 * R.even 2)) *
      sourceTriple (o 0) (o 1) (o 2) at ho
    rw [ho, leadingCoeff_mul, leadingCoeff_C]
    conv_lhs => rw [sourceTriple_factors, ← mul_assoc, ← C_mul]
    congr 1

/-- A sample in original phase cell `r` is between the reflected roots
specified by cell `6 - r` at its reciprocal squared frequency. -/
theorem septic_reflected_cell_roots {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) {r : ℕ} (hr : r ≤ 6) {w : ℝ} (hw : 0 < w)
    (hc : InPhaseCell r (rootPhase a w)) (j : Fin 3) :
    let S := septicReflectedAxisRoots hm hd hs
    ((2 * j.val + 1 ≤ 6 - r → S.even j < (w ^ 2)⁻¹) ∧
      (6 - r < 2 * j.val + 1 → (w ^ 2)⁻¹ < S.even j)) ∧
    ((2 * j.val + 2 ≤ 6 - r → S.odd j < (w ^ 2)⁻¹) ∧
      (6 - r < 2 * j.val + 2 → (w ^ 2)⁻¹ < S.odd j)) := by
  let R := axisRoots (by decide) hm hd hs
  let S := septicReflectedAxisRoots hm hd hs
  have hrev : j.rev.val = 2 - j.val := by simp [Fin.val_rev]
  have hj := j.isLt
  have hx := sq_pos_of_pos hw
  have he := septic_even_root_cell hm hd hs j.rev hw hc
  have ho := septic_odd_root_cell hm hd hs j.rev hw hc
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h
  · change (R.odd j.rev)⁻¹ < (w ^ 2)⁻¹
    exact (inv_lt_inv₀ (R.odd_pos j.rev) hx).mpr (ho.2 (by omega))
  · change (w ^ 2)⁻¹ < (R.odd j.rev)⁻¹
    exact (inv_lt_inv₀ hx (R.odd_pos j.rev)).mpr (ho.1 (by omega))
  · change (R.even j.rev)⁻¹ < (w ^ 2)⁻¹
    exact (inv_lt_inv₀ (R.even_pos j.rev) hx).mpr (he.2 (by omega))
  · change (w ^ 2)⁻¹ < (R.even j.rev)⁻¹
    exact (inv_lt_inv₀ hx (R.even_pos j.rev)).mpr (he.1 (by omega))

/-- A degree-seven weak spectrum with three positive contacts is strictly
positive between its second and third contacts. Its leading coefficient need not be one. -/
theorem saturated_reciprocal_spectrum_pos {Q : ℝ[X]} (hQ : Q ≠ 0) (hd : Q.natDegree ≤ 7)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x) {u v p w : ℝ} (hu : 0 < u) (huv : u < v)
    (hvp : v < p) (hpw : p < w) (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) (hQw : Q.eval w = 0) :
    0 < Q.eval p := by
  classical
  by_contra! h
  have hp := hu.trans (huv.trans hvp)
  have hQp := le_antisymm h (hn p hp.le)
  have hc := card_nonnegative_contacts_le hQ hd hn {u, v, p, w} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hu, hQu⟩
    · exact ⟨hu.trans huv, hQv⟩
    · exact ⟨hp, hQp⟩
    · exact ⟨hp.trans hpw, hQw⟩)
  simp [huv.ne, hvp.ne, hpw.ne, (huv.trans hvp).ne, (hvp.trans hpw).ne,
    (huv.trans (hvp.trans hpw)).ne] at hc

end

end SPR.N7
