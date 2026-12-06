import SPR.N7.WeakReference
import SPR.General.ContactAxes

/-!
# Distinct physical frequencies in the seventh-order certificate

At an interior coordinate the contact comes from the uniquely determined
ordinary vertex. At either endpoint the rows lie on a single positive
ray. Thus each selected coordinate occurs at most once in a certificate.
-/

namespace SPR.N7

open Polynomial SPR.General
open SPR.General.RadiusBound (evenAxis oddAxis)

noncomputable section

/-- Every interior compactified coordinate comes from a positive physical frequency. -/
theorem contact_frequency_square {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    ∃ w : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = u := by
  have hd : 0 < 1 - u := by linarith
  have hq := div_pos hu₀ hd
  refine ⟨Real.sqrt (u / (1 - u)), Real.sqrt_pos.2 hq, ?_⟩
  rw [Real.sq_sqrt hq.le]
  have hh : 1 + u / (1 - u) = 1 / (1 - u) := by
    apply (eq_div_iff hd.ne').2
    field_simp
    ring
  rw [hh]
  field_simp

/-- An interior certificate row has a positive physical frequency, zero
cleared pairing, and two nonzero numerator axis coordinates. -/
theorem contact_interior_frequency {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (i : Fin D.count) (hu₀ : 0 < D.coordinate i)
    (hu₁ : D.coordinate i < 1) :
    let b := numeratorPoly D.weak
    ∃ w : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = D.coordinate i ∧
      Segment.pairing (D.denominator i) b w = 0 ∧
      (evenAxis b).eval (w ^ 2) ≠ 0 ∧ (oddAxis b).eval (w ^ 2) ≠ 0 := by
  let b := numeratorPoly D.weak
  obtain ⟨w, hw, hwu⟩ := contact_frequency_square hu₀ hu₁
  have hp := D.contact i
  rw [← hwu, rowDot_at_frequency (D.member i).2.1.le, div_eq_zero_iff] at hp
  have hc : Segment.pairing (D.denominator i) b w = 0 := by
    refine hp.resolve_right ?_
    exact (pow_pos (by positivity : 0 < 1 + w ^ 2) _).ne'
  obtain ⟨hb, hdeg, _, hweak, _⟩ := weakReference_properties hs D
  obtain ⟨⟨j,hj,hjw⟩,⟨k,hk,hkw⟩⟩ := active_parity_widths_of_failure hs hf
  have hd : 2 ≤ b.natDegree := by
    change b.natDegree = 6 ∨ b.natDegree = 7 at hdeg
    omega
  obtain ⟨he, ho⟩ := weak_contact_axis_values_ne_zero hs (D.member i) hb hd
    (natDegree_numeratorPoly_le _) hweak ⟨j, hj, sub_pos.mp hjw⟩
    ⟨k, hk, sub_pos.mp hkw⟩ hw.ne' hc
  exact ⟨w, hw, hwu, hc, he, ho⟩

/-- An interior compactified row of a seventh-order failure certificate
is the actual ordinary vertex chosen by its weak numerator. -/
theorem contact_at_interior_is_vertex {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (i : Fin D.count) (hu₀ : 0 < D.coordinate i)
    (hu₁ : D.coordinate i < 1) :
    ∃ w : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = D.coordinate i ∧
      D.denominator i = contactVertex K (numeratorPoly D.weak) w := by
  obtain ⟨w, hw, hwu, hc, he, ho⟩ := contact_interior_frequency hs hf D i hu₀ hu₁
  obtain ⟨_, _, _, hweak, _⟩ := weakReference_properties hs D
  exact ⟨w, hw, hwu, eq_contactVertex_of_active_axes hs (D.member i) hweak hw.ne' hc he ho⟩

private theorem rowDot_single (r : RowSpace 7) (k : Fin 8) :
    rowDot r (Pi.single k 1) = r k := by
  classical
  simp [rowDot, Pi.single_apply]

private theorem zero_rows_pos_proportional {a b : ℝ[X]} (ha : 0 < a.coeff 0)
    (hb : 0 < b.coeff 0) :
    ∃ c : ℝ, 0 < c ∧ (compactRow (n := 7) a 0) = c • compactRow b 0 := by
  refine ⟨a.coeff 0 / b.coeff 0, div_pos ha hb, ?_⟩
  funext k
  rw [Pi.smul_apply, smul_eq_mul, ← rowDot_single (compactRow a 0) k,
    ← rowDot_single (compactRow b 0) k,
    rowDot_compactRow_zero, rowDot_compactRow_zero]
  field_simp

private theorem one_rows_eq {K : Box 7} {a b : ℝ[X]} (ha : K.Contains a)
    (hb : K.Contains b) : compactRow (n := 7) a 1 = compactRow b 1 := by
  have ha₇ : a.coeff 7 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
  have hb₇ : b.coeff 7 = 1 := by rw [← hb.2.1, coeff_natDegree, hb.1.leadingCoeff]
  funext k
  rw [← rowDot_single (compactRow a 1) k, ← rowDot_single (compactRow b 1) k,
    rowDot_compactRow_one ha.2.1.le, rowDot_compactRow_one hb.2.1.le, ha₇, hb₇]

/-- The full positive zero certificate from seventh-order first loss uses
distinct compactified squared frequencies. This includes both physical ends. -/
theorem contact_coordinates_injective {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) : Function.Injective D.coordinate := by
  intro i j hij
  have hi := D.coordinate_mem i
  by_cases h₀ : D.coordinate i = 0
  · have h₀' := hij.symm.trans h₀
    have hpos (k : Fin D.count) : 0 < (D.denominator k).coeff 0 :=
      Hurwitz.hurwitz_coeff_pos (hs _ (D.member k)) (by rw [(D.member k).1.leadingCoeff]; norm_num)
        0 (Nat.zero_le _)
    obtain ⟨c, hc, he⟩ := zero_rows_pos_proportional (hpos i) (hpos j)
    apply D.eq_of_pos_smul_row i j hc
    simpa only [h₀, h₀'] using he
  by_cases h₁ : D.coordinate i = 1
  · have h₁' := hij.symm.trans h₁
    apply D.independent.injective
    simpa only [h₁, h₁'] using one_rows_eq (D.member i) (D.member j)
  have hu₀ := lt_of_le_of_ne hi.1 (fun he ↦ h₀ he.symm)
  have hu₁ := lt_of_le_of_ne hi.2 h₁
  obtain ⟨w, hw, hwu, ha⟩ := contact_at_interior_is_vertex hs hf D i hu₀ hu₁
  obtain ⟨v, hv, hvu, hb⟩ :=
    contact_at_interior_is_vertex hs hf D j (hij ▸ hu₀) (hij ▸ hu₁)
  have he : w ^ 2 / (1 + w ^ 2) = v ^ 2 / (1 + v ^ 2) := hwu.trans (hij.trans hvu.symm)
  field_simp at he
  have he' : w ^ 2 = v ^ 2 := by linarith
  have hwv : w = v := by nlinarith
  apply D.independent.injective
  simp only [ha, hb, hwv, hij]

/-- The original indices of the same certificate can be enumerated in
strictly increasing order of compactified squared frequency. -/
theorem contact_coordinates_sorted {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    ∃ e : Fin D.count ≃ Fin D.count, StrictMono (D.coordinate ∘ e) := by
  classical
  let S := Finset.univ.image D.coordinate
  have hij := contact_coordinates_injective hs hf D
  have hc : S.card = D.count := by simp [S, Finset.card_image_of_injective _ hij]
  let f (i : Fin D.count) : S := ⟨D.coordinate i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hf' : Function.Bijective f := by
    constructor
    · intro i j h
      exact hij (congrArg Subtype.val h)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  let g := Equiv.ofBijective f hf'
  refine ⟨(S.orderIsoOfFin hc).toEquiv.trans g.symm, ?_⟩
  intro i j h
  have hF (k : Fin D.count) : D.coordinate (g.symm (S.orderIsoOfFin hc k)) =
      (S.orderIsoOfFin hc k : ℝ) := congrArg Subtype.val (g.apply_symm_apply _)
  change D.coordinate (g.symm (S.orderIsoOfFin hc i)) <
    D.coordinate (g.symm (S.orderIsoOfFin hc j))
  rw [hF, hF]
  exact (S.orderIsoOfFin hc).strictMono h

end

end SPR.N7
