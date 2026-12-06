import SPR.N7.CanonicalContact

/-!
# Physical moments of the canonical seventh-order certificate

The scalar factors give the actual signed heights at finite positive
frequencies. Removing the compactification rescales each positive
weight and leaves only the physical constant and leading end terms.
-/

namespace SPR.N7

open Polynomial Set Complex SPR.General SPR.General.RadiusBound

noncomputable section

/-- An interior scalar row recovers its original frequency and its real
height. The row factor is the height multiplied by the compact coordinate. -/
theorem PhysicalContactRow.interior_height {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (r : PhysicalContactRow K (numeratorPoly D.weak))
    (hu : r.coordinate ∈ Ioo 0 1) :
    let b := numeratorPoly D.weak
    ∃ w l : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = r.coordinate ∧ l ≠ 0 ∧
      r.factor = r.coordinate * l ∧
      (evenAxis r.denominator).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l ∧
      (oddAxis r.denominator).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l := by
  let b := numeratorPoly D.weak
  obtain ⟨w, hw, hwu⟩ := contact_frequency_square hu.1 hu.2
  have hp := r.reference_pairing_zero
  rw [← hwu, rowDot_at_frequency r.member.2.1.le, div_eq_zero_iff] at hp
  have hc : Segment.pairing r.denominator b w = 0 :=
    hp.resolve_right (pow_pos (by positivity : 0 < 1 + w ^ 2) _).ne'
  obtain ⟨hb, hdeg, _, hweak, _⟩ := weakReference_properties hs D
  obtain ⟨⟨j, hj, hjw⟩, ⟨k, hk, hkw⟩⟩ := active_parity_widths_of_failure hs hf
  have hdb : 2 ≤ b.natDegree := by
    change b.natDegree = 6 ∨ b.natDegree = 7 at hdeg
    omega
  obtain ⟨he, _⟩ := weak_contact_axis_values_ne_zero hs r.member hb hdb
    (natDegree_numeratorPoly_le _) hweak ⟨j, hj, sub_pos.mp hjw⟩
    ⟨k, hk, sub_pos.mp hkw⟩ hw.ne' hc
  obtain ⟨l, ⟨hl, hL, hR⟩, _⟩ :=
    existsUnique_contact_height (hs r.denominator r.member) hc he
  obtain ⟨p, hpd, hpD⟩ :=
    exists_weakReference_contactDeterminant_eq hs hf D (compactPullback_degree_le 6 1)
  let f : RowSpace 7 := fun j ↦ p.coeff j
  have hfp : numeratorPoly f = p := numeratorPoly_eq_of_degree hpd
  have hf₁ := r.pairing f
  have hf₂ := interior_row_scalar r.member.2.1.le (natDegree_numeratorPoly_le D.weak) f hwu hL hR
  rw [hfp, hpD, compactScalarEval_pullback (by simp : (1 : ℝ[X]).natDegree ≤ 6)
    r.coordinate_mem, eval_one, mul_one] at hf₁ hf₂
  exact ⟨w, l, hw, hwu, hl, hf₁.symm.trans hf₂, hL, hR⟩

/-- A real signed height means that the actual denominator is the reference
evaluation multiplied by the frequency on the imaginary axis and that height. -/
theorem value_of_physical_height {a b : ℝ[X]} {w l : ℝ}
    (he : (evenAxis a).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l)
    (ho : (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l) :
    Segment.value a (axis w) = axis w * (l : ℂ) * Segment.value b (axis w) := by
  apply Complex.ext
  · simp only [axis, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, one_mul, zero_sub, neg_zero, zero_add, sub_zero]
    rw [value_evenAxis, value_oddAxis, he]
    ring
  · simp only [axis, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, one_mul, zero_sub, neg_zero, zero_add, sub_zero]
    rw [value_oddAxis, value_evenAxis, ho]
    ring

/-- The positive physical frequency order agrees with the compactified order. -/
theorem sq_lt_of_compact_frequency_lt {w v : ℝ}
    (h : w ^ 2 / (1 + w ^ 2) < v ^ 2 / (1 + v ^ 2)) : w ^ 2 < v ^ 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  linarith

/-- Uncompactify an ordered positive dependence on eight actual rows. Each
finite interior term keeps the same denominator and a strictly positive
weight. The two possible end terms are the true ordinary coefficients. -/
theorem exists_uncompactified_contactMoment {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (r : Fin 8 → PhysicalContactRow K (numeratorPoly D.weak))
    (horder : StrictMono (fun i ↦ (r i).coordinate)) (μ : Fin 8 → ℝ) (hμ : ∀ i, 0 < μ i)
    (hz : ∑ i, μ i • compactRow (n := 7) (r i).denominator (r i).coordinate = 0) :
    let S := Finset.univ.filter (fun i : Fin 8 ↦ (r i).coordinate ∈ Ioo 0 1)
    ∃ (w ν l : Fin 8 → ℝ),
      (∀ i ∈ S, 0 < w i ∧ 0 < ν i ∧
        (w i) ^ 2 / (1 + (w i) ^ 2) = (r i).coordinate ∧
        (r i).factor = (r i).coordinate * l i ∧ l i ≠ 0 ∧
        Segment.value (r i).denominator (axis (w i)) =
          axis (w i) * (l i : ℂ) * Segment.value (numeratorPoly D.weak) (axis (w i))) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → (w i) ^ 2 < (w j) ^ 2) ∧
      ∀ f : RowSpace 7,
        ∑ i ∈ S, ν i * Segment.pairing (r i).denominator (numeratorPoly f) (w i) =
          -(if (r 0).coordinate = 0 then μ 0 * (r 0).denominator.coeff 0 * f 0 else 0) -
          (if (r 7).coordinate = 1 then μ 7 * f (Fin.last 7) else 0) := by
  classical
  let S := Finset.univ.filter (fun i : Fin 8 ↦ (r i).coordinate ∈ Ioo 0 1)
  have hchoose (i : Fin 8) : ∃ w l : ℝ, (r i).coordinate ∈ Ioo 0 1 →
      0 < w ∧ w ^ 2 / (1 + w ^ 2) = (r i).coordinate ∧ l ≠ 0 ∧
      (r i).factor = (r i).coordinate * l ∧
      Segment.value (r i).denominator (axis w) =
        axis w * (l : ℂ) * Segment.value (numeratorPoly D.weak) (axis w) := by
    by_cases hi : (r i).coordinate ∈ Ioo 0 1
    · obtain ⟨w, l, hw, hwu, hl, hf, hE, hO⟩ := (r i).interior_height hs hf D hi
      exact ⟨w, l, fun _ ↦ ⟨hw, hwu, hl, hf, value_of_physical_height hE hO⟩⟩
    · exact ⟨0, 0, fun h ↦ (hi h).elim⟩
  choose w l hw using hchoose
  let ν (i : Fin 8) := μ i / (1 + (w i) ^ 2) ^ 7
  have hv (i : Fin 8) : 0 < ν i := div_pos (hμ i) (by positivity)
  refine ⟨w, ν, l, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hw₀, hu, hl, hrl, hval⟩ := hw i (Finset.mem_filter.mp hi).2
    exact ⟨hw₀, hv i, hu, hrl, hl, hval⟩
  · intro i hi j hj hij
    apply sq_lt_of_compact_frequency_lt
    rw [(hw i (Finset.mem_filter.mp hi).2).2.1, (hw j (Finset.mem_filter.mp hj).2).2.1]
    exact horder hij
  · intro f
    change ∑ i ∈ S, ν i * Segment.pairing (r i).denominator (numeratorPoly f) (w i) =
      -(if (r 0).coordinate = 0 then μ 0 * (r 0).denominator.coeff 0 * f 0 else 0) -
      (if (r 7).coordinate = 1 then μ 7 * f (Fin.last 7) else 0)
    have hsum : ∑ i, μ i * rowDot (compactRow (r i).denominator (r i).coordinate) f = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, rowFunctional_apply] using
        congrArg (rowFunctional f) hz
    have hzonly (i : Fin 8) (hi : (r i).coordinate = 0) : i = 0 := by
      by_contra hne
      have h := horder (lt_of_le_of_ne (Fin.zero_le i) (fun h ↦ hne h.symm))
      change (r 0).coordinate < (r i).coordinate at h
      linarith [(r 0).coordinate_mem.1]
    have honly (i : Fin 8) (hi : (r i).coordinate = 1) : i = 7 := by
      by_contra hne
      have h := horder (lt_of_le_of_ne (Fin.le_last i) hne)
      change (r i).coordinate < (r 7).coordinate at h
      linarith [(r 7).coordinate_mem.2]
    have hterm (i : Fin 8) :
        μ i * rowDot (compactRow (r i).denominator (r i).coordinate) f =
          (if i ∈ S then ν i * Segment.pairing (r i).denominator (numeratorPoly f) (w i)
            else 0) +
          (if i = 0 ∧ (r 0).coordinate = 0 then μ 0 * (r 0).denominator.coeff 0 * f 0 else 0) +
          (if i = 7 ∧ (r 7).coordinate = 1 then μ 7 * f (Fin.last 7) else 0) := by
      rcases eq_or_lt_of_le (r i).coordinate_mem.1 with h₀ | h₀
      · have hi := hzonly i h₀.symm
        subst i
        have hnot : (0 : Fin 8) ∉ S := by simp [S, h₀.symm]
        rw [← h₀, rowDot_compactRow_zero]
        simp [hnot, h₀.symm, mul_comm, mul_left_comm]
      rcases eq_or_lt_of_le (r i).coordinate_mem.2 with h₁ | h₁
      · have hi := honly i h₁
        subst i
        have hnot : (7 : Fin 8) ∉ S := by simp [S, h₁]
        have ha₇ : (r 7).denominator.coeff 7 = 1 := by
          calc
            _ = (r 7).denominator.coeff (r 7).denominator.natDegree :=
              congrArg (r 7).denominator.coeff (r 7).member.2.1.symm
            _ = 1 := (r 7).member.1.coeff_natDegree
        rw [h₁, rowDot_compactRow_one (r 7).member.2.1.le, ha₇]
        simp [hnot, h₁]
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, h₁⟩
      have hn₀ : ¬ (i = 0 ∧ (r 0).coordinate = 0) := by
        rintro ⟨rfl, h⟩
        exact h₀.ne' h
      have hn₁ : ¬ (i = 7 ∧ (r 7).coordinate = 1) := by
        rintro ⟨rfl, h⟩
        exact h₁.ne h
      rw [if_pos hi, if_neg hn₀, if_neg hn₁, add_zero, add_zero,
        ← (hw i ⟨h₀, h₁⟩).2.1, rowDot_at_frequency (r i).member.2.1.le]
      dsimp [ν]
      ring
    simp only [hterm, Finset.sum_add_distrib] at hsum
    have hfinite : ∑ i, (if i ∈ S then ν i *
        Segment.pairing (r i).denominator (numeratorPoly f) (w i) else 0) =
        ∑ i ∈ S, ν i * Segment.pairing (r i).denominator (numeratorPoly f) (w i) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hfinite] at hsum
    by_cases h₀ : (r 0).coordinate = 0 <;> by_cases h₁ : (r 7).coordinate = 1
    all_goals
      simp [h₀, h₁] at hsum ⊢
      linarith

end

end SPR.N7
