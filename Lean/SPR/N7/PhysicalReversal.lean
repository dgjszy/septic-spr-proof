import SPR.N7.ContactWordRealization

/-!
# The physical reversal of the seven-degree contact certificate

Reversing through degree seven interchanges the even and odd axes up
to the common negative sign and reversal through degree three. This
transfers all eight real numerator coordinates, including the two
endpoint columns, and takes a strictly Hurwitz degree-seven source
to a strictly Hurwitz reflected source.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Reversal through degree seven interchanges the two parity axes. -/
theorem axes_reflect_seven {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    evenAxis (p.reflect 7) = -(oddAxis p).reflect 3 ∧
      oddAxis (p.reflect 7) = -(evenAxis p).reflect 3 := by
  have hdeg : (p.reflect 7).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le le_rfl hp)
  constructor
  · ext j
    by_cases hj : j < 4
    · interval_cases j <;> norm_num [coeff_evenAxis, coeff_oddAxis, coeff_reflect, revAt]
    · rw [coeff_eq_zero_of_natDegree_lt ((evenAxis_degree_le hdeg).trans_lt (by omega)),
        coeff_neg, coeff_reflect, revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt ((oddAxis_degree_le hp).trans_lt (by omega)), neg_zero]
  · ext j
    by_cases hj : j < 4
    · interval_cases j <;> norm_num [coeff_evenAxis, coeff_oddAxis, coeff_reflect, revAt]
    · rw [coeff_eq_zero_of_natDegree_lt ((oddAxis_degree_le hdeg).trans_lt (by omega)),
        coeff_neg, coeff_reflect, revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt ((evenAxis_degree_le hp).trans_lt (by omega)), neg_zero]

/-- The reflected cleared spectrum obeys the inverse-frequency
identity for every real degree-at-most-seven test numerator. -/
theorem pairingSpectrum_reflect_seven_eval {a b : ℝ[X]} (ha : a.natDegree ≤ 7)
    (hb : b.natDegree ≤ 7) {x : ℝ} (hx : 0 < x) :
    (pairingSpectrum 7 (a.reflect 7) (b.reflect 7)).eval x =
      x ^ 7 * (pairingSpectrum 7 a b).eval x⁻¹ := by
  have evalAxes {p q : ℝ[X]} (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 7)
      {t : ℝ} (ht : 0 ≤ t) :
      (pairingSpectrum 7 p q).eval t = (evenAxis q).eval t * (evenAxis p).eval t +
        t * (oddAxis q).eval t * (oddAxis p).eval t := by
    have h := pairingSpectrum_eval_frequency hp hq (Real.sqrt t)
    rw [pairing_axes, Real.sq_sqrt ht] at h
    exact h
  have hₐ : (a.reflect 7).natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl ha)
  have hᵦ : (b.reflect 7).natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hb)
  have evReflect {p : ℝ[X]} (hd : p.natDegree ≤ 3) :
      (p.reflect 3).eval x = x ^ 3 * p.eval x⁻¹ := by
    simpa only [inv_inv] using eval_reflect_inverse hd (inv_ne_zero hx.ne')
  rw [evalAxes hₐ hᵦ hx.le, evalAxes ha hb (inv_nonneg.mpr hx.le)]
  simp only [(axes_reflect_seven ha).1, (axes_reflect_seven ha).2,
    (axes_reflect_seven hb).1, (axes_reflect_seven hb).2, eval_neg,
    evReflect (evenAxis_degree_le ha), evReflect (oddAxis_degree_le ha),
    evReflect (evenAxis_degree_le hb), evReflect (oddAxis_degree_le hb)]
  field_simp
  ring

/-- Reversal preserves strict Hurwitz stability for each actual
degree-seven source. A deficient degree is excluded because it
could introduce a zero at the origin. -/
theorem isHurwitz_reflect_seven {a : ℝ[X]} (ha : IsHurwitz a) (hd : a.natDegree = 7) :
    IsHurwitz (a.reflect 7) := by
  intro z hz
  have hzero : (a.reflect 7).coeff 0 ≠ 0 := by
    have h := congrArg a.coeff hd.symm
    rw [coeff_natDegree] at h
    rw [coeff_reflect, revAt_zero]
    exact h.trans_ne (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd))
  have hz_eval : (a.reflect 7).eval₂ (algebraMap ℝ ℂ) z = 0 := by
    simpa only [Polynomial.IsRoot, eval_map] using hz
  have hzne : z ≠ 0 := by
    intro he
    rw [he, eval₂_at_zero] at hz_eval
    exact hzero (Complex.ofReal_eq_zero.mp hz_eval)
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hzne)
  have hroot : (a.map (algebraMap ℝ ℂ)).IsRoot z⁻¹ := by
    rw [Polynomial.IsRoot, eval_map]
    apply (eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) z⁻¹ 7 a hd.le).mp
    simpa only [invOf_eq_inv, inv_inv] using hz_eval
  have h := ha z⁻¹ hroot
  rw [Complex.inv_re] at h
  exact neg_of_div_neg_left h (Complex.normSq_nonneg z)

/-- Reversing the original zero-column moment cancellation gives a
top-column cancellation with strictly positive transported weights. -/
theorem reflect_seven_zero_end_moments {ι : Type} [Fintype ι]
    {a : ι → ℝ[X]} {t weight : ι → ℝ} {mass : ℝ}
    (ha : ∀ i, (a i).natDegree ≤ 7) (ht : ∀ i, 0 < t i) (hw : ∀ i, 0 < weight i)
    (hm : ∀ b : ℝ[X], b.natDegree ≤ 7 →
      (∑ i, weight i * (pairingSpectrum 7 (a i) b).eval (t i)) = -mass * b.coeff 0) :
    (∀ i, 0 < weight i * t i ^ 7) ∧
    ∀ b : ℝ[X], b.natDegree ≤ 7 →
      (∑ i, (weight i * t i ^ 7) *
        (pairingSpectrum 7 ((a i).reflect 7) b).eval ((t i)⁻¹)) =
      -mass * b.coeff 7 := by
  refine ⟨fun i ↦ mul_pos (hw i) (pow_pos (ht i) 7), ?_⟩
  intro b hb
  have hdeg : (b.reflect 7).natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hb)
  have h := hm (b.reflect 7) hdeg
  rw [coeff_reflect, revAt_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  have he := pairingSpectrum_reflect_seven_eval (ha i) hdeg (inv_pos.mpr (ht i))
  rw [reflect_reflect, inv_inv] at he
  rw [he, ← mul_assoc, mul_assoc (weight i), ← mul_pow, mul_inv_cancel₀ (ht i).ne', one_pow, mul_one]

/-- In the physical-origin branch the original seven actual rows
give seven reflected stable sources. Their inverse-frequency
pairings, with the transported positive weights, cancel every test
column except the top one. -/
theorem FiniteContactWitness.reflected_origin_moments {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) (h₀ : (numeratorPoly D.weak).coeff 0 = 0) :
    let k := physicalPhaseWordKind (numeratorPoly D.weak)
    let a (i : Fin k.rows) := T.denominator (k.rowIndex i)
    let t (i : Fin k.rows) := (T.frequency (k.rowIndex i)) ^ 2
    let weight (i : Fin k.rows) := T.weight (k.rowIndex i) * (t i) ^ 7
    k.rows = 7 ∧ 0 < T.zeroMass ∧
      (∀ i, IsHurwitz ((a i).reflect 7) ∧ 0 < (t i)⁻¹ ∧ 0 < weight i) ∧
      ∀ p : ℝ[X], p.natDegree ≤ 7 →
        (∑ i, weight i * (pairingSpectrum 7 ((a i).reflect 7) p).eval ((t i)⁻¹)) =
        -T.zeroMass * p.coeff 7 := by
  let k := physicalPhaseWordKind (numeratorPoly D.weak)
  let a (i : Fin k.rows) := T.denominator (k.rowIndex i)
  let t (i : Fin k.rows) := (T.frequency (k.rowIndex i)) ^ 2
  let weight (i : Fin k.rows) := T.weight (k.rowIndex i)
  obtain ⟨hindex, _, _⟩ := physicalPhaseWordKind_geometry hs hf D B
  have hi (i : Fin k.rows) : k.rowIndex i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [hindex]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ht (i : Fin k.rows) : 0 < t i := sq_pos_of_pos (T.physical _ (hi i)).1
  have hw (i : Fin k.rows) : 0 < weight i := (T.physical _ (hi i)).2.1
  have ha (i : Fin k.rows) : (a i).natDegree ≤ 7 := (T.member _).2.1.le
  have htop : T.topMass = 0 := by
    have hn := (weakReference_has_nonzero_endpoint hs hf D).resolve_left (not_not_intro h₀)
    exact le_antisymm (le_of_not_gt (fun h ↦ hn (T.topMass_pos.mp h))) T.topMass_nonneg
  have hm (p : ℝ[X]) (hp : p.natDegree ≤ 7) :
      (∑ i, weight i * (pairingSpectrum 7 (a i) p).eval (t i)) = -T.zeroMass * p.coeff 0 := by
    let f : RowSpace 7 := fun j ↦ p.coeff j
    have h := T.moment f
    rw [numeratorPoly_eq_of_degree hp, htop, zero_mul, sub_zero, hindex,
      Finset.sum_image (fun i _ j _ h ↦ k.rowIndex_strictMono.injective h)] at h
    simpa only [f, a, t, weight, pairingSpectrum_eval_frequency (ha _) hp] using h
  obtain ⟨hw', hm'⟩ := reflect_seven_zero_end_moments ha ht hw hm
  have hrows : k.rows = 7 := by simp [k, physicalPhaseWordKind, h₀, PhaseWordKind.rows]
  refine ⟨hrows, T.zeroMass_pos.mpr h₀, fun i ↦ ⟨?_, inv_pos.mpr (ht i), hw' i⟩, hm'⟩
  exact isHurwitz_reflect_seven (hs _ (T.member _)) (T.member _).2.1

end

end SPR.N7
