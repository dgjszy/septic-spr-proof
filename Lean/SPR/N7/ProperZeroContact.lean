import SPR.N7.PhysicalContactMoments

/-!
# The proper reference with one root at the origin

In this degree-six branch the reference is a positive multiple of (s c(s))
with (c) monic Hurwitz of degree five. The canonical certificate has
six actual positive contacts and both end rows. Their physical heights
alternate with first sign positive and last sign negative.
-/

namespace SPR.N7

open Polynomial Complex Set SPR.General

noncomputable section

/-- Normalize the Hurwitz factor of a weak reference that vanishes at the origin. -/
theorem weakReference_origin_factor {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) {n : ℕ} (hn : (numeratorPoly D.weak).natDegree = n + 1)
    (h₀ : (numeratorPoly D.weak).coeff 0 = 0) :
    ∃ (c : ℝ[X]) (γ : ℝ), c.Monic ∧ c.natDegree = n ∧ IsHurwitz c ∧ 0 < γ ∧
      numeratorPoly D.weak = C γ * (X * c) := by
  let b := numeratorPoly D.weak
  obtain ⟨_, _, hbpos, _, _⟩ := weakReference_properties hs D
  obtain ⟨e, d, he, hbd, hd⟩ := weakReference_factor hs hf D
  have he₁ : e = 1 := by
    by_contra h
    have he₀ : e = 0 := by omega
    have hEq : b = d := by simpa [he₀] using hbd
    have hval : Segment.value d 0 = 0 := by
      rw [← hEq, Segment.value, eval₂_at_zero]
      exact congrArg (algebraMap ℝ ℂ) h₀ |>.trans (map_zero _)
    exact Segment.value_ne_zero hd (by simp) hval
  have hEq : b = X * d := by simpa [he₁] using hbd
  have hd₀ : d ≠ 0 := by
    intro h
    change 0 < b.leadingCoeff at hbpos
    simp [hEq, h] at hbpos
  let γ := d.leadingCoeff
  have hγ : 0 < γ := by
    change 0 < b.leadingCoeff at hbpos
    simpa [hEq, γ, leadingCoeff_mul] using hbpos
  let c := C γ⁻¹ * d
  have hg : IsUnit (γ⁻¹) := (inv_ne_zero hγ.ne').isUnit
  have hdd : d.natDegree = n := by
    change b.natDegree = n + 1 at hn
    rw [hEq, natDegree_mul X_ne_zero hd₀, natDegree_X] at hn
    omega
  have hc : c.Monic := by
    unfold c Monic
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ hγ.ne'
  have hcd : c.natDegree = n := (natDegree_C_mul_of_isUnit hg d).trans hdd
  have hH : IsHurwitz c := by
    intro z hz
    apply hd z
    simp only [IsRoot, c, Polynomial.map_mul, map_C, eval_mul, eval_C] at hz
    have hn : (algebraMap ℝ ℂ) γ⁻¹ ≠ 0 := by
      change ((γ⁻¹ : ℝ) : ℂ) ≠ 0
      exact_mod_cast inv_ne_zero hγ.ne'
    exact (mul_eq_zero.mp hz).resolve_left hn
  refine ⟨c, γ, hc, hcd, hH, hγ, ?_⟩
  calc
    b = X * d := hEq
    _ = C γ * (X * c) := by
      unfold c
      calc
        X * d = C (γ * γ⁻¹) * (X * d) := by rw [mul_inv_cancel₀ hγ.ne', C_1, one_mul]
        _ = _ := by rw [C_mul]; ring

/-- The proper-zero reference has a monic fifth-degree strict Hurwitz factor. -/
theorem weakReference_properZero_factor {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (h₆ : (numeratorPoly D.weak).natDegree = 6)
    (h₀ : (numeratorPoly D.weak).coeff 0 = 0) :
    ∃ (c : ℝ[X]) (γ : ℝ), c.Monic ∧ c.natDegree = 5 ∧ IsHurwitz c ∧ 0 < γ ∧
      numeratorPoly D.weak = C γ * (X * c) :=
  weakReference_origin_factor hs hf D (n := 5) h₆ h₀

private def sixPositiveIndex (i : Fin 6) : Fin 8 := i.succ.castSucc

private theorem sixPositiveIndex_strictMono : StrictMono sixPositiveIndex := by
  intro i j hij
  change (i : ℕ) + 1 < (j : ℕ) + 1
  exact Nat.add_lt_add_right hij 1

private theorem positive_indices_of_both_ends {K : Box 7} {b : ℝ[X]}
    {r : Fin 8 → PhysicalContactRow K b} (horder : StrictMono (fun i ↦ (r i).coordinate))
    (h₀ : (r 0).coordinate = 0) (h₁ : (r 7).coordinate = 1) :
    Finset.univ.filter (fun i : Fin 8 ↦ (r i).coordinate ∈ Ioo 0 1) =
      Finset.univ.image sixPositiveIndex := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    have hj₀ : j ≠ 0 := fun he ↦ h.1.ne' (he ▸ h₀)
    have hj₁ : j ≠ 7 := fun he ↦ h.2.ne (he ▸ h₁)
    have hj₀' : 0 < (j : ℕ) := by omega
    have hj₁' : (j : ℕ) < 7 := by omega
    refine ⟨⟨(j : ℕ) - 1, by omega⟩, ?_⟩
    apply Fin.ext
    change (j : ℕ) - 1 + 1 = (j : ℕ)
    omega
  · rintro ⟨i, rfl⟩
    have hl : (0 : Fin 8) < sixPositiveIndex i := by
      change 0 < (i : ℕ) + 1
      omega
    have hr : sixPositiveIndex i < (7 : Fin 8) := by
      change (i : ℕ) + 1 < 7
      omega
    exact ⟨h₀ ▸ horder hl, h₁ ▸ horder hr⟩

private theorem value_of_properZero_height {a b c : ℝ[X]} {γ w l : ℝ}
    (h : Segment.value a (axis w) = axis w * (l : ℂ) * Segment.value b (axis w))
    (hb : b = C γ * (X * c)) :
    Segment.value a (axis w) = (-((w ^ 2) * γ * l) : ℝ) * Segment.value c (axis w) := by
  rw [h, hb, Segment.value_mul, Segment.value_C, Segment.value_mul]
  have hz : Segment.value (X : ℝ[X]) (axis w) = axis w :=
    eval₂_X (algebraMap ℝ ℂ) (axis w)
  rw [hz]
  have ha : (axis w) ^ 2 = -(w : ℂ) ^ 2 := by
    simp [axis, mul_pow, I_sq]
  push_cast
  calc
    _ = (axis w) ^ 2 * ((γ : ℂ) * (l : ℂ)) * Segment.value c (axis w) := by ring
    _ = _ := by rw [ha]; ring

/-- The actual proper-zero branch produces six ordered positive contact
frequencies with alternating real heights and a full original moment
with two strictly positive physical endpoint masses. -/
theorem exists_properZero_contact_setup {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (h₆ : (numeratorPoly D.weak).natDegree = 6)
    (h₀ : (numeratorPoly D.weak).coeff 0 = 0) :
    ∃ (c : ℝ[X]) (γ : ℝ), c.Monic ∧ c.natDegree = 5 ∧ IsHurwitz c ∧ 0 < γ ∧
      numeratorPoly D.weak = C γ * (X * c) ∧
      (∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a (X * c) w) ∧
      ∃ (a : Fin 6 → ℝ[X]) (w ν ℓ : Fin 6 → ℝ) (m₀ mInf : ℝ),
        StrictMono (fun i ↦ (w i) ^ 2) ∧ 0 < m₀ ∧ 0 < mInf ∧
        (∀ i : Fin 6, K.Contains (a i) ∧ 0 < w i ∧ 0 < ν i ∧
          0 < (-1 : ℝ) ^ (i : ℕ) * ℓ i ∧
          Segment.value (a i) (axis (w i)) = (-ℓ i : ℝ) * Segment.value c (axis (w i))) ∧
        ∀ f : RowSpace 7,
          ∑ i, ν i * Segment.pairing (a i) (numeratorPoly f) (w i) =
            -m₀ * f 0 - mInf * f (Fin.last 7) := by
  obtain ⟨c, γ, hc, hcd, hH, hγ, hbc⟩ := weakReference_properZero_factor hs hf D h₆ h₀
  obtain ⟨r, μ, τ, hr, hzero, hone, hτ, hsign, hμ, hsum⟩ := exists_canonical_contactRows hs hf D
  have h₇ : (numeratorPoly D.weak).coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu₀ := hzero.mpr h₀
  have hu₁ := hone.mpr h₇
  have hτpos := hτ (Or.inl h₀)
  have hS := positive_indices_of_both_ends hr hu₀ hu₁
  obtain ⟨w, ν, l, hphys, hord, hmom⟩ := exists_uncompactified_contactMoment hs hf D r hr μ hμ hsum
  have hmem (i : Fin 6) :
      sixPositiveIndex i ∈ Finset.univ.filter (fun j : Fin 8 ↦ (r j).coordinate ∈ Ioo 0 1) := by
    rw [hS]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hm₀ : 0 < μ 0 * (r 0).denominator.coeff 0 :=
    mul_pos (hμ 0)
      (Hurwitz.hurwitz_coeff_pos (hs _ (r 0).member)
        (by rw [(r 0).member.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _))
  obtain ⟨_, _, _, hweak, _⟩ := weakReference_properties hs D
  have hnorm (a : ℝ[X]) (ha : K.Contains a) (ω : ℝ) : 0 ≤ ratioRe a (X * c) ω := by
    have h := hweak a ha ω
    change 0 ≤ (Segment.value (numeratorPoly D.weak) (axis ω) /
      Segment.value a (axis ω)).re at h
    rw [hbc, Segment.value_mul, Segment.value_C, mul_div_assoc, re_ofReal_mul] at h
    exact nonneg_of_mul_nonneg_right h hγ
  let e := sixPositiveIndex
  let ℓ (i : Fin 6) := (w (e i)) ^ 2 * γ * l (e i)
  refine ⟨c, γ, hc, hcd, hH, hγ, hbc, hnorm,
    (fun i ↦ (r (e i)).denominator), w ∘ e, ν ∘ e, ℓ,
    μ 0 * (r 0).denominator.coeff 0, μ 7, ?_, hm₀, hμ 7, ?_, ?_⟩
  · intro i j hij
    exact hord _ (hmem i) _ (hmem j) (sixPositiveIndex_strictMono hij)
  · intro i
    obtain ⟨hw, hv, _, hfactor, _, hval⟩ := hphys (e i) (hmem i)
    refine ⟨(r (e i)).member, hw, hv, ?_, value_of_properZero_height hval hbc⟩
    have hpar : (-1 : ℝ) ^ (7 - (e i : ℕ)) = (-1 : ℝ) ^ (i : ℕ) := by
      fin_cases i <;> norm_num [e, sixPositiveIndex]
    have hp := hsign (e i)
    rw [hpar, hfactor] at hp
    have hcoord := (Finset.mem_filter.mp (hmem i)).2.1
    have hl : 0 < (-1 : ℝ) ^ (i : ℕ) * l (e i) := by
      apply pos_of_mul_pos_right _ (mul_nonneg hτpos.le hcoord.le)
      convert hp using 1
      ring
    calc
      _ = ((w (e i)) ^ 2 * γ) * ((-1 : ℝ) ^ (i : ℕ) * l (e i)) := by dsimp [ℓ]; ring
      _ > 0 := mul_pos (mul_pos (sq_pos_of_pos hw) hγ) hl
  · intro f
    have hh := hmom f
    rw [hS, Finset.sum_image (sixPositiveIndex_strictMono.injective.injOn),
      if_pos hu₀, if_pos hu₁] at hh
    simpa only [Function.comp_apply, e, neg_mul] using hh

end

end SPR.N7
