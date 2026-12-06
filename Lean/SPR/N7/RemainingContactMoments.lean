import SPR.N7.ProperZeroExclusion

/-!
# The seven- and eight-point physical failure certificates

The double endpoint has been excluded. The surviving canonical certificate
has either eight finite positive rows, or seven and exactly one physical
endpoint. This module keeps the signed heights and all eight ordinary
coefficient tests on the same original box.
-/

namespace SPR.N7

open Polynomial Set Complex SPR.General

noncomputable section

/-- Positive-frequency indices in the canonical eight-row order. The reference
coefficients determine whether to omit either physical end. -/
def finiteContactIndices (b : ℝ[X]) : Finset (Fin 8) :=
  Finset.univ.filter fun i ↦ (i ≠ 0 ∨ b.coeff 0 ≠ 0) ∧ (i ≠ 7 ∨ b.coeff 7 ≠ 0)

private theorem finiteContactIndices_eq {K : Box 7} {b : ℝ[X]}
    (r : Fin 8 → PhysicalContactRow K b) (hr : StrictMono (fun i ↦ (r i).coordinate))
    (hz : (r 0).coordinate = 0 ↔ b.coeff 0 = 0)
    (ho : (r 7).coordinate = 1 ↔ b.coeff 7 = 0) :
    Finset.univ.filter (fun i ↦ (r i).coordinate ∈ Ioo 0 1) = finiteContactIndices b := by
  classical
  have hlo (i : Fin 8) : 0 < (r i).coordinate ↔ i ≠ 0 ∨ b.coeff 0 ≠ 0 := by
    by_cases hi : i = 0
    · subst i
      simp only [ne_eq, not_true_eq_false, false_or, ← hz]
      exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (r 0).coordinate_mem.1 (Ne.symm h)⟩
    · have hi' : (0 : Fin 8) < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
      exact ⟨fun _ ↦ Or.inl hi, fun _ ↦ (r 0).coordinate_mem.1.trans_lt (hr hi')⟩
  have hhi (i : Fin 8) : (r i).coordinate < 1 ↔ i ≠ 7 ∨ b.coeff 7 ≠ 0 := by
    by_cases hi : i = 7
    · subst i
      simp only [ne_eq, not_true_eq_false, false_or, ← ho]
      exact ⟨ne_of_lt, lt_of_le_of_ne (r 7).coordinate_mem.2⟩
    · have hi' : i < (7 : Fin 8) := lt_of_le_of_ne (Fin.le_last i) hi
      exact ⟨fun _ ↦ Or.inl hi, fun _ ↦ (hr hi').trans_le (r 7).coordinate_mem.2⟩
  ext i
  simp only [finiteContactIndices, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo,
    hlo, hhi]

/-- The two physical reference coefficients cannot both vanish on a failed
box's actual weak witness. -/
theorem weakReference_has_nonzero_endpoint {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    (numeratorPoly D.weak).coeff 0 ≠ 0 ∨ (numeratorPoly D.weak).coeff 7 ≠ 0 := by
  by_cases h₀ : (numeratorPoly D.weak).coeff 0 = 0
  · right
    intro h₇
    obtain ⟨_, hd, hl, _, _⟩ := weakReference_properties hs D
    rcases hd with h₆ | hdeg
    · exact weakReference_properZero_impossible hs hf D h₆ h₀
    · have h := congrArg (numeratorPoly D.weak).coeff hdeg.symm
      rw [h₇, coeff_natDegree] at h
      exact hl.ne' h.symm
  · exact Or.inl h₀

/-- The three remaining types have either a Hurwitz reference of degree six
or seven, or a seventh-degree reference with one origin factor and a
strict Hurwitz factor of degree six. -/
theorem weakReference_remaining_types {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    let b := numeratorPoly D.weak
    (b.natDegree = 7 ∧ b.coeff 0 ≠ 0 ∧ IsHurwitz b) ∨
      (b.natDegree = 6 ∧ b.coeff 0 ≠ 0 ∧ IsHurwitz b) ∨
      (b.natDegree = 7 ∧ b.coeff 0 = 0 ∧
        ∃ c : ℝ[X], ∃ k : ℝ, c.Monic ∧ c.natDegree = 6 ∧ IsHurwitz c ∧
          0 < k ∧ b = C k * (X * c)) := by
  let b := numeratorPoly D.weak
  obtain ⟨_, hdeg, _, _, _⟩ := weakReference_properties hs D
  change b.natDegree = 6 ∨ b.natDegree = 7 at hdeg
  by_cases h₀ : b.coeff 0 = 0
  · right
    right
    have hd : b.natDegree = 7 := hdeg.resolve_left
      (fun h₆ ↦ weakReference_properZero_impossible hs hf D h₆ h₀)
    exact ⟨hd, h₀, weakReference_origin_factor hs hf D (n := 6) hd h₀⟩
  · obtain ⟨e, d, he, hb, hd⟩ := weakReference_factor hs hf D
    change b = X ^ e * d at hb
    have he₀ : e = 0 := by
      by_contra hn
      have he₁ : e = 1 := by omega
      exact h₀ (by rw [hb, he₁, pow_one, coeff_X_mul_zero])
    have hbH : IsHurwitz b := by simpa [hb, he₀] using hd
    rcases hdeg with h₆ | h₇
    · exact Or.inr (Or.inl ⟨h₆, h₀, hbH⟩)
    · exact Or.inl ⟨h₇, h₀, hbH⟩

/-- Canonical finite contact data with the original eight-column moments. -/
structure FiniteContactWitness (K : Box 7) (b : ℝ[X]) where
  denominator : Fin 8 → ℝ[X]
  frequency : Fin 8 → ℝ
  weight : Fin 8 → ℝ
  height : Fin 8 → ℝ
  zeroMass : ℝ
  topMass : ℝ
  orientation : ℝ
  member : ∀ i, K.Contains (denominator i)
  zeroMass_nonneg : 0 ≤ zeroMass
  topMass_nonneg : 0 ≤ topMass
  zeroMass_pos : 0 < zeroMass ↔ b.coeff 0 = 0
  topMass_pos : 0 < topMass ↔ b.coeff 7 = 0
  orientation_pos : b.coeff 0 = 0 ∨ b.coeff 7 = 0 → 0 < orientation
  physical : ∀ i ∈ finiteContactIndices b,
    0 < frequency i ∧ 0 < weight i ∧
    0 < orientation * ((-1 : ℝ) ^ (7 - (i : ℕ)) * height i) ∧
    Segment.value (denominator i) (axis (frequency i)) =
      axis (frequency i) * (height i : ℂ) * Segment.value b (axis (frequency i))
  ordered : ∀ i ∈ finiteContactIndices b, ∀ j ∈ finiteContactIndices b,
    i < j → (frequency i) ^ 2 < (frequency j) ^ 2
  moment : ∀ f : RowSpace 7,
    ∑ i ∈ finiteContactIndices b, weight i * Segment.pairing (denominator i)
      (numeratorPoly f) (frequency i) = -zeroMass * f 0 - topMass * f (Fin.last 7)

/-- The number of finite rows is seven at a single physical end and eight
if both physical coefficients are nonzero. -/
theorem FiniteContactWitness.card {K : Box 7} {b : ℝ[X]} (D : FiniteContactWitness K b)
    (h : b.coeff 0 ≠ 0 ∨ b.coeff 7 ≠ 0) :
    (finiteContactIndices b).card =
      if 0 < D.zeroMass ∨ 0 < D.topMass then 7 else 8 := by
  by_cases h₀ : b.coeff 0 = 0 <;> by_cases h₇ : b.coeff 7 = 0
  · exact (h.elim (fun h ↦ h h₀) (fun h ↦ h h₇)).elim
  · rw [if_pos (Or.inl (D.zeroMass_pos.mpr h₀))]
    rw [show finiteContactIndices b = Finset.univ.erase 0 by
      ext i; simp [finiteContactIndices, h₀, h₇]]
    decide
  · rw [if_pos (Or.inr (D.topMass_pos.mpr h₇))]
    rw [show finiteContactIndices b = Finset.univ.erase 7 by
      ext i; simp [finiteContactIndices, h₀, h₇]]
    decide
  · rw [if_neg (fun h ↦ h.elim (fun h ↦ h₀ (D.zeroMass_pos.mp h))
      (fun h ↦ h₇ (D.topMass_pos.mp h)))]
    simp [finiteContactIndices, h₀, h₇]

/-- The physical witness is obtained from the same reference and same box
as the first-loss certificate. -/
theorem exists_finiteContactWitness {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    Nonempty (FiniteContactWitness K (numeratorPoly D.weak)) := by
  classical
  obtain ⟨r, μ, τ, hr, hz, ho, hτ, hsign, hμ, hsum⟩ := exists_canonical_contactRows hs hf D
  obtain ⟨w, ν, l, hphys, hord, hmom⟩ := exists_uncompactified_contactMoment hs hf D r hr μ hμ hsum
  have hS := finiteContactIndices_eq r hr hz ho
  rw [hS] at hphys hord hmom
  have ha₀ : 0 < (r 0).denominator.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs _ (r 0).member)
      (by rw [(r 0).member.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  let m₀ := if (r 0).coordinate = 0 then μ 0 * (r 0).denominator.coeff 0 else 0
  let m₇ := if (r 7).coordinate = 1 then μ 7 else 0
  have hm₀ : 0 < m₀ ↔ (numeratorPoly D.weak).coeff 0 = 0 := by
    by_cases h : (r 0).coordinate = 0 <;> simp [m₀, h, ← hz, mul_pos (hμ 0) ha₀]
  have hm₇ : 0 < m₇ ↔ (numeratorPoly D.weak).coeff 7 = 0 := by
    by_cases h : (r 7).coordinate = 1 <;> simp [m₇, h, ← ho, hμ 7]
  refine ⟨⟨fun i ↦ (r i).denominator, w, ν, l, m₀, m₇, τ, (fun i ↦ (r i).member),
    ?_, ?_, hm₀, hm₇, hτ, ?_, hord, ?_⟩⟩
  · dsimp only [m₀]
    split_ifs
    · exact (mul_pos (hμ 0) ha₀).le
    · exact le_rfl
  · dsimp only [m₇]
    split_ifs
    · exact (hμ 7).le
    · exact le_rfl
  · intro i hi
    obtain ⟨hwi, hνi, _, hfactor, _, hvalue⟩ := hphys i hi
    have hi' : i ∈ Finset.univ.filter (fun j : Fin 8 ↦ (r j).coordinate ∈ Ioo 0 1) := by
      rwa [hS]
    have hcoord := (Finset.mem_filter.mp hi').2.1
    have hp := hsign i
    rw [hfactor] at hp
    have hp' : 0 < (r i).coordinate * (τ * ((-1 : ℝ) ^ (7 - (i : ℕ)) * l i)) := by
      convert hp using 1
      ring
    exact ⟨hwi, hνi, pos_of_mul_pos_right hp' hcoord.le, hvalue⟩
  · intro f
    rw [hmom]
    dsimp only [m₀, m₇]
    split_ifs <;> ring

/-- A failure of the original seventh-order proposition supplies a stable failed
box of minimal width score, with seven or eight positive-frequency rows and
at most one nonzero physical endpoint mass. -/
theorem firstLoss_finite_contacts (hf : ¬ RobustSPRStatement) :
    ∃ (K : Box 7) (D : K.ContactCertificate)
      (T : FiniteContactWitness K (numeratorPoly D.weak)),
      K.Stable ∧ ¬ K.HasSPR ∧
      (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
      (T.zeroMass = 0 ∨ T.topMass = 0) ∧
      (finiteContactIndices (numeratorPoly D.weak)).card =
        if 0 < T.zeroMass ∨ 0 < T.topMass then 7 else 8 := by
  obtain ⟨K, hs, hfail, hmin, ⟨D⟩⟩ := firstLoss_minimal_width hf
  obtain ⟨T⟩ := exists_finiteContactWitness hs hfail D
  have hEnds := weakReference_has_nonzero_endpoint hs hfail D
  refine ⟨K, D, T, hs, hfail, hmin, ?_, T.card hEnds⟩
  rcases hEnds with h₀ | h₇
  · exact Or.inl ((le_of_not_gt fun h ↦ h₀ (T.zeroMass_pos.mp h)).antisymm T.zeroMass_nonneg)
  · exact Or.inr ((le_of_not_gt fun h ↦ h₇ (T.topMass_pos.mp h)).antisymm T.topMass_nonneg)

end

end SPR.N7
