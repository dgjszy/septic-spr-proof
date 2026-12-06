import SPR.General.CompactScalar
import SPR.N7.ContactDeterminant
import SPR.N7.ContactSupport
import Mathlib.LinearAlgebra.Lagrange

/-!
# Scalar moments of an actual seventh-order contact certificate

Each physical contact row becomes one signed compactified polynomial
evaluation. The signs of the two endpoint factors are forced. Since
all six-degree scalar tests are available, a positive dependence of
distinct actual rows must have exactly eight nodes.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- The zero endpoint pairing becomes a negative multiple of the constant
coordinate of the scalar test when the weak reference vanishes there. -/
theorem zero_row_scalar {a b : ℝ[X]} (hb₀ : b.coeff 0 = 0) (hb₁ : b.coeff 1 ≠ 0)
    (f : RowSpace 7) :
    rowDot (compactRow a 0) f =
      (-a.coeff 0 / b.coeff 1) *
        compactScalarEval 6 (contactDeterminant b (numeratorPoly f)) 0 := by
  rw [rowDot_compactRow_zero, compactScalarEval_zero, contactDeterminant_coeff_zero,
    hb₀, zero_mul, zero_sub]
  have hf₀ : (numeratorPoly f).coeff 0 = f 0 := coeff_numeratorPoly f 0
  rw [hf₀]
  field_simp

/-- The infinite endpoint pairing becomes a positive multiple of the
highest scalar coefficient when the weak reference drops degree. -/
theorem one_row_scalar {a b : ℝ[X]} (ha : a.Monic) (had : a.natDegree = 7)
    (hb : b.natDegree ≤ 7) (hb₇ : b.coeff 7 = 0) (hb₆ : b.coeff 6 ≠ 0)
    (f : RowSpace 7) :
    rowDot (compactRow a 1) f =
      (1 / b.coeff 6) * compactScalarEval 6 (contactDeterminant b (numeratorPoly f)) 1 := by
  have ha₇ : a.coeff 7 = 1 := by rw [← had, coeff_natDegree, ha.leadingCoeff]
  have hf₇ : (numeratorPoly f).coeff 7 = f (Fin.last 7) :=
    coeff_numeratorPoly f (Fin.last 7)
  rw [rowDot_compactRow_one had.le, ha₇, compactScalarEval_one,
    contactDeterminant_coeff_six hb (natDegree_numeratorPoly_le _),
    hb₇, zero_mul, sub_zero, hf₇, mul_one]
  field_simp

/-- At an interior contact the factor is the actual height times the
compactified squared frequency. -/
theorem interior_row_scalar {a b : ℝ[X]} (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 7)
    (f : RowSpace 7) {w l : ℝ} {u : ℝ} (hu : w ^ 2 / (1 + w ^ 2) = u)
    (he : (evenAxis a).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l)
    (ho : (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l) :
    rowDot (compactRow a u) f = u * l *
      compactScalarEval 6 (contactDeterminant b (numeratorPoly f)) u := by
  rw [← hu, rowDot_at_frequency ha, pairing_of_contact_height he ho,
    compactScalarEval_at_physical
      (contactDeterminant_degree_le hb (natDegree_numeratorPoly_le _)) (sq_nonneg w)]
  change _ = _ * ((evenAxis b * oddAxis (numeratorPoly f) -
    oddAxis b * evenAxis (numeratorPoly f)).eval (w ^ 2) / (1 + w ^ 2) ^ 6)
  have hw : (1 + w ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The coefficient signs and exact row identity for the scalar reduction
of one original certificate. Interior factors retain the actual height. -/
structure ScalarContactData {K : Box 7} (D : K.ContactCertificate) where
  factor : Fin D.count → ℝ
  nonzero : ∀ i, factor i ≠ 0
  negative_at_zero : ∀ i, D.coordinate i = 0 → factor i < 0
  positive_at_one : ∀ i, D.coordinate i = 1 → 0 < factor i
  interior : ∀ i, 0 < D.coordinate i → D.coordinate i < 1 →
    ∃ w l : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = D.coordinate i ∧
      factor i = D.coordinate i * l ∧
      (evenAxis (D.denominator i)).eval (w ^ 2) =
        -(w ^ 2) * (oddAxis (numeratorPoly D.weak)).eval (w ^ 2) * l ∧
      (oddAxis (D.denominator i)).eval (w ^ 2) =
        (evenAxis (numeratorPoly D.weak)).eval (w ^ 2) * l
  pairing : ∀ i (f : RowSpace 7), rowDot (compactRow (D.denominator i) (D.coordinate i)) f =
    factor i * compactScalarEval 6 (contactDeterminant (numeratorPoly D.weak) (numeratorPoly f))
      (D.coordinate i)

private theorem exists_scalar_contact_factor {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (i : Fin D.count) :
    let b := numeratorPoly D.weak
    let a := D.denominator i
    let u := D.coordinate i
    ∃ c : ℝ, c ≠ 0 ∧ (u = 0 → c < 0) ∧ (u = 1 → 0 < c) ∧
      (0 < u → u < 1 → ∃ w l : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = u ∧
        c = u * l ∧ (evenAxis a).eval (w ^ 2) =
          -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l ∧
        (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l) ∧
      ∀ f : RowSpace 7, rowDot (compactRow a u) f =
        c * compactScalarEval 6 (contactDeterminant b (numeratorPoly f)) u := by
  let b := numeratorPoly D.weak
  let a := D.denominator i
  have ha : K.Contains a := D.member i
  have hu : D.coordinate i ∈ Icc 0 1 := D.coordinate_mem i
  have hcontact : rowDot (compactRow a (D.coordinate i)) D.weak = 0 := D.contact i
  obtain ⟨hb₆, hb₁⟩ := weakReference_coeff_six_one_pos hs hf D
  by_cases hu₀ : D.coordinate i = 0
  · have ha₀ : 0 < a.coeff 0 :=
      Hurwitz.hurwitz_coeff_pos (hs a ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
    have hc : -a.coeff 0 / b.coeff 1 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha₀) hb₁
    rw [hu₀, rowDot_compactRow_zero] at hcontact
    have hb₀ : b.coeff 0 = 0 := by
      rw [show b.coeff 0 = D.weak 0 from coeff_numeratorPoly _ 0]
      exact (mul_eq_zero.mp hcontact).resolve_right ha₀.ne'
    refine ⟨-a.coeff 0 / b.coeff 1, hc.ne, fun _ ↦ hc, ?_, ?_, ?_⟩
    · simp [hu₀]
    · simp [hu₀]
    · intro f
      rw [hu₀]
      exact zero_row_scalar hb₀ hb₁.ne' f
  by_cases hu₁ : D.coordinate i = 1
  · have ha₇ : a.coeff 7 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    have hc : 0 < 1 / b.coeff 6 := one_div_pos.mpr hb₆
    rw [hu₁, rowDot_compactRow_one ha.2.1.le, ha₇, mul_one] at hcontact
    have hb₇ : b.coeff 7 = 0 :=
      (coeff_numeratorPoly D.weak (Fin.last 7)).trans hcontact
    refine ⟨1 / b.coeff 6, hc.ne', ?_, fun _ ↦ hc, ?_, ?_⟩
    · simp [hu₁]
    · simp [hu₁]
    · intro f
      rw [hu₁]
      exact one_row_scalar ha.1 ha.2.1 (natDegree_numeratorPoly_le _) hb₇ hb₆.ne' f
  have hu_pos : 0 < D.coordinate i := lt_of_le_of_ne hu.1 (fun h ↦ hu₀ h.symm)
  have hu_lt : D.coordinate i < 1 := lt_of_le_of_ne hu.2 hu₁
  obtain ⟨w, hw, hwu, hpair, he, _⟩ := contact_interior_frequency hs hf D i hu_pos hu_lt
  obtain ⟨l, ⟨hl, hL, hR⟩, _⟩ := existsUnique_contact_height (hs a ha) hpair he
  refine ⟨D.coordinate i * l, mul_ne_zero hu_pos.ne' hl, ?_, ?_,
    fun _ _ ↦ ⟨w, l, hw, hwu, rfl, hL, hR⟩, ?_⟩
  · exact fun h ↦ (hu₀ h).elim
  · exact fun h ↦ (hu₁ h).elim
  · intro f
    exact interior_row_scalar ha.2.1.le (natDegree_numeratorPoly_le _) f hwu hL hR

/-- Produce the scalar data from the same weak numerator, actual rows and
physical coordinate used by the original positive dependence. -/
theorem exists_scalarContactData {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) : Nonempty (ScalarContactData D) := by
  classical
  choose c hne h₀ h₁ hi hpair using exists_scalar_contact_factor hs hf D
  exact ⟨⟨c, hne, h₀, h₁, hi, hpair⟩⟩

/-- Every polynomial of degree at most six is annihilated by the scalar
evaluation weights induced by the full coefficient zero relation. -/
theorem ScalarContactData.zero_moment {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    {D : K.ContactCertificate} (S : ScalarContactData D) {p : ℝ[X]} (hp : p.natDegree ≤ 6) :
    ∑ i, (D.weight i * S.factor i) * p.eval (D.coordinate i) = 0 := by
  obtain ⟨f, hfd, hfD⟩ := exists_weakReference_contactDeterminant_eq hs hf D
    (compactPullback_degree_le 6 p)
  let v : RowSpace 7 := fun j ↦ f.coeff j
  have hv : numeratorPoly v = f := numeratorPoly_eq_of_degree hfd
  have horig : ∑ i, D.weight i * rowDot (compactRow (D.denominator i) (D.coordinate i)) v = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero, rowFunctional_apply] using
      congrArg (rowFunctional v) D.zero_rows
  simp only [S.pairing, hv, hfD, compactScalarEval_pullback hp (D.coordinate_mem _),
    mul_assoc] at horig ⊢
  exact horig

/-- Every first-loss certificate of a stable failed seventh-order box has
exactly eight rows. This counts the physical endpoints when present. -/
theorem contact_count_eq_eight {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) : D.count = 8 := by
  classical
  obtain ⟨S⟩ := exists_scalarContactData hs hf D
  have hn : D.count ≠ 0 := by
    intro h
    have he : IsEmpty (Fin D.count) := by rw [h]; infer_instance
    simpa using D.weight_sum
  have hinj := contact_coordinates_injective hs hf D
  by_contra hne
  have hlt : D.count ≤ 7 := by have := D.count_le; omega
  let i : Fin D.count := ⟨0, Nat.pos_of_ne_zero hn⟩
  let p := Lagrange.basis Finset.univ D.coordinate i
  have hdeg : p.natDegree ≤ 6 := by
    rw [Lagrange.natDegree_basis hinj.injOn (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have h := S.zero_moment hs hf hdeg
  rw [Finset.sum_eq_single i] at h
  · rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i), mul_one] at h
    exact (mul_ne_zero (D.weight_pos i).ne' (S.nonzero i)) h
  · intro j hj hji
    rw [Lagrange.eval_basis_of_ne hji.symm hj, mul_zero]
  · simp

end

end SPR.N7
