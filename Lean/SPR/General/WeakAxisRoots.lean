import SPR.General.WeakBoundaryRoots
import SPR.General.StableBoxes
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Boundary zeros and independent denominator evaluations

At a common zero of the numerator on the imaginary axis, each nonnegative
pairing has a local minimum. The derivative of the numerator evaluation
is then orthogonal to every actual denominator evaluation. Independent
real and imaginary coefficient variations force this derivative to vanish.
-/

namespace SPR.General

open Polynomial Complex Set
open scoped Topology

noncomputable section

/-- Chain rule for polynomial evaluation along the imaginary axis. -/
theorem eval_axis_hasDerivAt (p : ℂ[X]) (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval (axis t)) (p.derivative.eval (axis w) * I) w := by
  have hi : HasDerivAt (fun z : ℂ ↦ I * z) I (w : ℂ) := by
    simpa using (hasDerivAt_id (w : ℂ)).const_mul I
  exact (((p.hasDerivAt (axis w)).comp (w : ℂ) hi).comp_ofReal)

private theorem derivative_orthogonal_of_weak {a b : ℝ[X]} {w : ℝ}
    (ha : IsHurwitz a) (hweak : ∀ t : ℝ, 0 ≤ ratioRe a b t)
    (hzero : Segment.value b (axis w) = 0) :
    ((b.map Complex.ofRealHom).derivative.eval (axis w) * I *
      star (Segment.value a (axis w))).re = 0 := by
  let A := a.map Complex.ofRealHom
  let B := b.map Complex.ofRealHom
  have hval (p : ℝ[X]) (t : ℝ) :
      (p.map Complex.ofRealHom).eval (axis t) = Segment.value p (axis t) :=
    eval_map Complex.ofRealHom (axis t)
  have hB : B.eval (axis w) = 0 := (hval b w).trans hzero
  have hD := (eval_axis_hasDerivAt B w).mul (eval_axis_hasDerivAt A w).star
  have hRe := reCLM.hasFDerivAt.comp_hasDerivAt w hD
  have hd : HasDerivAt (fun t ↦ Segment.pairing a b t)
      ((B.derivative.eval (axis w) * I * star (A.eval (axis w))).re) w := by
    change HasDerivAt (fun t ↦ (Segment.value b (axis t) *
      star (Segment.value a (axis t))).re) _ w
    simp only [reCLM_apply, hB, zero_mul, add_zero] at hRe
    simpa only [A, B, hval] using hRe
  have hmin : IsLocalMin (Segment.pairing a b) w := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (by simp)
    intro t _
    have hw := hweak t
    change 0 ≤ (Segment.value b (axis t) / Segment.value a (axis t)).re at hw
    change 0 ≤ (Segment.value b (I * (t : ℂ)) / Segment.value a (I * (t : ℂ))).re at hw
    rw [Segment.real_ratio] at hw
    have hnorm := normSq_pos.mpr (Segment.value_ne_zero ha (z := axis t) (by simp [axis]))
    have hpair : 0 ≤ Segment.pairing a b t := by
      simpa using (le_div_iff₀ hnorm).mp hw
    change Segment.pairing a b w ≤ Segment.pairing a b t
    have hpairw : Segment.pairing a b w = 0 := by
      change (Segment.value b (axis w) * star (Segment.value a (axis w))).re = 0
      simp [hzero]
    rw [hpairw]
    exact hpair
  simpa [A, B, hval] using hmin.hasDerivAt_eq_zero hd

private theorem value_of_single_change {n : ℕ} (K : Box n) (j : Fin n) (z : ℂ) :
    Segment.value (monicPoly (Function.update K.lower j (K.upper j))) z -
      Segment.value (monicPoly K.lower) z =
        ((K.upper j - K.lower j : ℝ) : ℂ) * z ^ (j : ℕ) := by
  classical
  simp only [value_monicPoly, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp [Function.update_self, ofReal_sub, sub_mul]
  · intro k _ hkj
    simp [Function.update_of_ne hkj]
  · simp

/-- Even powers on the imaginary axis are real. -/
theorem axis_pow_even {w : ℝ} {j : ℕ} (hj : j % 2 = 0) :
    (axis w) ^ j = ((-(w ^ 2)) ^ (j / 2) : ℝ) := by
  have he : j = 2 * (j / 2) := by omega
  conv_lhs => rw [he]
  simp [pow_mul, axis, mul_pow, I_sq, ofReal_pow]

/-- Odd powers on the imaginary axis are purely imaginary. -/
theorem axis_pow_odd {w : ℝ} {j : ℕ} (hj : j % 2 = 1) :
    (axis w) ^ j = I * (((-(w ^ 2)) ^ (j / 2) * w : ℝ) : ℂ) := by
  have he : j = 2 * (j / 2) + 1 := by omega
  conv_lhs => rw [he, pow_succ]
  rw [axis_pow_even (by omega)]
  have he' : 2 * (j / 2) / 2 = j / 2 := by omega
  rw [he']
  push_cast
  unfold axis
  ring

/-- In a stable box with at least one positive width of each parity, a
nonzero proper weak numerator has no nonzero imaginary-axis zero. -/
theorem weak_value_axis_ne_zero {n : ℕ} {K : Box n} (hs : K.Stable)
    {b : ℝ[X]} (hb : b ≠ 0) (hdb : b.natDegree ≤ n)
    (hweak : ∀ a, K.Contains a → ∀ t : ℝ, 0 ≤ ratioRe a b t)
    (he : ∃ j : Fin n, (j : ℕ) % 2 = 0 ∧ K.lower j < K.upper j)
    (ho : ∃ j : Fin n, (j : ℕ) % 2 = 1 ∧ K.lower j < K.upper j)
    {w : ℝ} (hw : w ≠ 0) : Segment.value b (axis w) ≠ 0 := by
  classical
  intro hzero
  let a := monicPoly K.lower
  let B := b.map Complex.ofRealHom
  let D := B.derivative.eval (axis w) * I
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  have horth (a' : ℝ[X]) (ha' : K.Contains a') :
      (D * star (Segment.value a' (axis w))).re = 0 :=
    derivative_orthogonal_of_weak (hs a' ha') (hweak a' ha') hzero
  have hchange (j : Fin n) :
      (D * star (((K.upper j - K.lower j : ℝ) : ℂ) * axis w ^ (j : ℕ))).re = 0 := by
    let a' := monicPoly (Function.update K.lower j (K.upper j))
    have ha' : K.Contains a' := by
      apply K.contains_monicPoly
      intro k
      by_cases hk : k = j
      · subst k
        simp [K.ordered]
      · simpa [Function.update_of_ne hk] using K.ordered k
    rw [← value_of_single_change K j (axis w)]
    change (D * star (Segment.value a' (axis w) - Segment.value a (axis w))).re = 0
    rw [star_sub, mul_sub, sub_re, horth a' ha', horth a ha, sub_self]
  obtain ⟨i,hi,hiw⟩ := he
  obtain ⟨j,hj,hjw⟩ := ho
  have hwi : (K.upper i - K.lower i) * (-(w ^ 2)) ^ ((i : ℕ) / 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hiw.ne') (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hw)))
  have hwj : (K.upper j - K.lower j) * ((-(w ^ 2)) ^ ((j : ℕ) / 2) * w) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hjw.ne')
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hw))) hw)
  have hstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have hstarI : star I = -I := Complex.conj_I
  have hre : D.re = 0 := by
    have h := hchange i
    rw [axis_pow_even hi, ← ofReal_mul, hstar] at h
    have h' : D.re * ((K.upper i - K.lower i) * (-(w ^ 2)) ^ ((i : ℕ) / 2)) = 0 := by
      simpa only [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using h
    exact (mul_eq_zero.mp h').resolve_right hwi
  have him : D.im = 0 := by
    have h := hchange j
    rw [axis_pow_odd hj, mul_left_comm, ← ofReal_mul, star_mul,
      hstar, hstarI, mul_comm _ (-I), ← mul_assoc] at h
    have h' : D.im * ((K.upper j - K.lower j) * ((-(w ^ 2)) ^ ((j : ℕ) / 2) * w)) = 0 := by
      simpa only [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
        Complex.neg_re, Complex.neg_im, I_re, I_im, neg_zero, mul_neg, mul_one,
        zero_sub, neg_neg] using h
    exact (mul_eq_zero.mp h').resolve_right hwj
  have hD : D = 0 := Complex.ext (by simpa using hre) (by simpa using him)
  have hd : B.derivative.eval (axis w) = 0 :=
    (mul_eq_zero.mp hD).resolve_right I_ne_zero
  have hbB : B ≠ 0 := by
    intro h
    exact hb (Polynomial.map_injective Complex.ofRealHom ofReal_injective
      (by simpa [B] using h))
  have haA : (a.map Complex.ofRealHom).eval (axis w) ≠ 0 := by
    rw [eval_map]
    exact Segment.value_ne_zero (hs a ha) (by simp [axis])
  have hM := rootMultiplicity_le_one_of_positive_ratio hbB (by simp [axis]) haA
    (fun z hz ↦ by
      simpa only [B, eval_map] using
        weak_ratio_interior ha.1 ha.2.1 (hs a ha) hdb hb (hweak a ha) hz)
  have hR : B.IsRoot (axis w) := by simpa [IsRoot, B, eval_map] using hzero
  exact hM.not_gt ((one_lt_rootMultiplicity_iff_isRoot hbB).mpr ⟨hR, hd⟩)

/-- All zeros of a proper nonzero weak numerator lie in the open left
half-plane, apart from at most one zero at the origin, provided both
parities of a stable box have an active coefficient. -/
theorem weak_factor_hurwitz {n : ℕ} {K : Box n} (hs : K.Stable)
    {b : ℝ[X]} (hb : b ≠ 0) (hdb : b.natDegree ≤ n)
    (hweak : ∀ a, K.Contains a → ∀ t : ℝ, 0 ≤ ratioRe a b t)
    (he : ∃ j : Fin n, (j : ℕ) % 2 = 0 ∧ K.lower j < K.upper j)
    (ho : ∃ j : Fin n, (j : ℕ) % 2 = 1 ∧ K.lower j < K.upper j) :
    ∃ (e : ℕ) (d : ℝ[X]), e ≤ 1 ∧ b = X ^ e * d ∧ IsHurwitz d := by
  let a := monicPoly K.lower
  let B := b.map Complex.ofRealHom
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have hright {z : ℂ} (hz : 0 < z.re) :
      0 < (Segment.value b z / Segment.value a z).re :=
    weak_ratio_interior ha.1 ha.2.1 (hs a ha) hdb hb (hweak a ha) hz
  have hbB : B ≠ 0 := (Polynomial.map_ne_zero_iff ofReal_injective).mpr hb
  have haA : (a.map Complex.ofRealHom).eval 0 ≠ 0 := by
    rw [eval_map]
    exact Segment.value_ne_zero (hs a ha) (by simp)
  have hmult := rootMultiplicity_le_one_of_positive_ratio hbB (by simp : (0 : ℂ).re = 0)
    haA (fun z hz ↦ by simpa only [B, eval_map] using hright hz)
  let e := b.rootMultiplicity 0
  have he₁ : e ≤ 1 := by
    have hmap := Polynomial.eq_rootMultiplicity_map (p := b) (f := Complex.ofRealHom)
      ofReal_injective (0 : ℝ)
    simpa only [e, hmap, map_zero, B] using hmult
  obtain ⟨d, hf, hd⟩ := b.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hb (0 : ℝ)
  have hf' : b = X ^ e * d := by simpa [e] using hf
  refine ⟨e, d, he₁, hf', ?_⟩
  intro z hz
  by_contra! hzre
  have hzd : Segment.value d z = 0 := by simpa [IsRoot, Segment.value, eval_map] using hz
  have hzb : Segment.value b z = 0 := by
    rw [hf']
    change eval₂ (algebraMap ℝ ℂ) z (X ^ e * d) = 0
    rw [eval₂_mul]
    change _ * Segment.value d z = 0
    rw [hzd, mul_zero]
  have hre : z.re = 0 := (le_of_not_gt (fun h ↦ by
    have hpos := hright h
    simp [hzb] at hpos)).antisymm hzre
  have hzim : z.im = 0 := by
    by_contra hne
    have hzaxis : z = axis z.im := by
      apply Complex.ext
      · simp [axis, hre]
      · simp [axis, Complex.mul_im]
    exact weak_value_axis_ne_zero hs hb hdb hweak he ho hne (hzaxis ▸ hzb)
  have hz₀ : z = 0 := Complex.ext (by simpa) (by simpa)
  have hd0 : d.eval 0 = 0 := by
    have h : (d.map Complex.ofRealHom).eval 0 = 0 := by
      simpa only [eval_map, hz₀] using hzd
    rw [eval_zero_map] at h
    exact ofReal_injective (h.trans Complex.ofReal_zero.symm)
  exact hd (dvd_iff_isRoot.mpr hd0)

end

end SPR.General
