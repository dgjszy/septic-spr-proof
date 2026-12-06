import SPR.N7.LastWordResolventAlgebra

/-!
# The three exact strict prices of one true five-row source

The first strict chord removes the middle odd source root.
The second strict chord removes the first odd source root.
The final residue sum keeps the same last source root until
its value is compared at the actual last contact.
-/

namespace SPR.N7

open Set

/-- Orders shared by the five actual lower-source rows and
the three poles of their common reference. -/
structure LastWordFiveFeeChart where
  p : Fin 3 → ℝ
  weight : Fin 3 → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  g : ℝ
  z : ℝ
  f : ℝ
  p_first : p 0 < a
  early_source : g ∈ Ioo a b
  early_pole : b < p 1
  middle_pole : p 1 < c
  middle_source : z ∈ Ioo c d
  late_pole : d < p 2
  last_pole : p 2 < e
  last_source : e < f
  w₀ : 0 < weight 0
  w₁ : weight 1 < 0
  w₂ : 0 < weight 2

namespace LastWordFiveFeeChart

variable (F : LastWordFiveFeeChart)

/-- Divide the true residues by the first and last source factors. -/
noncomputable def Yweights (i : Fin 3) : ℝ :=
  F.weight i / ((F.f - F.p i) * (F.g - F.p i))

/-- Divide the true residues by the other endpoint of the first chord. -/
noncomputable def Zweights (i : Fin 3) : ℝ :=
  F.weight i / ((F.f - F.p i) * (F.c - F.p i))

/-- The final residues have both contact factors fixed. -/
noncomputable def Kweights (i : Fin 3) : ℝ :=
  F.weight i / ((F.c - F.p i) * (F.b - F.p i))

/-- The first divided difference keeps both true source roots. -/
noncomputable def Y : ℝ → ℝ := lastWordResolvent F.p F.Yweights

/-- The second divided difference has the original last root. -/
noncomputable def Z : ℝ → ℝ := lastWordResolvent F.p F.Zweights

/-- The final three positive residue prices at the same real frequencies. -/
noncomputable def K : ℝ → ℝ := lastWordResolvent F.p F.Kweights

/-- The three physical reference poles are strictly ordered. -/
theorem pole_order : StrictMono F.p := by
  have h₀ : F.p 0 < F.p 1 := F.p_first.trans
    (F.early_source.1.trans (F.early_source.2.trans F.early_pole))
  have h₁ : F.p 1 < F.p 2 := F.middle_pole.trans
    (F.middle_source.1.trans (F.middle_source.2.trans F.late_pole))
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
  · exact h₀
  · exact h₀.trans h₁
  · exact h₁

/-- The exact pole signs in the first physical gap. -/
theorem first_gap {x : ℝ} (hx : x ∈ Icc F.a F.b) :
    0 < x - F.p 0 ∧ x - F.p 1 < 0 ∧ x - F.p 2 < 0 := by
  have h := hx.2.trans_lt F.early_pole
  exact ⟨sub_pos.mpr (F.p_first.trans_le hx.1), sub_neg.mpr h,
    sub_neg.mpr (h.trans (F.pole_order (by decide : (1 : Fin 3) < 2)))⟩

/-- The exact pole signs in the middle physical gap. -/
theorem middle_gap {x : ℝ} (hx : x ∈ Icc F.c F.d) :
    0 < x - F.p 0 ∧ 0 < x - F.p 1 ∧ x - F.p 2 < 0 := by
  have hy := F.middle_pole.trans_le hx.1
  exact ⟨sub_pos.mpr ((F.pole_order (by decide : (0 : Fin 3) < 1)).trans hy),
    sub_pos.mpr hy, sub_neg.mpr (hx.2.trans_lt F.late_pole)⟩

/-- The first gap has no reference pole. -/
theorem first_gap_ne {x : ℝ} (hx : x ∈ Icc F.a F.b) (i : Fin 3) : x ≠ F.p i := by
  obtain ⟨h₀, h₁, h₂⟩ := F.first_gap hx
  fin_cases i
  · exact (sub_pos.mp h₀).ne'
  · exact (sub_neg.mp h₁).ne
  · exact (sub_neg.mp h₂).ne

/-- The middle gap has no reference pole. -/
theorem middle_gap_ne {x : ℝ} (hx : x ∈ Icc F.c F.d) (i : Fin 3) : x ≠ F.p i := by
  obtain ⟨h₀, h₁, h₂⟩ := F.middle_gap hx
  fin_cases i
  · exact (sub_pos.mp h₀).ne'
  · exact (sub_pos.mp h₁).ne'
  · exact (sub_neg.mp h₂).ne

/-- All reference poles are strictly before the last contact. -/
theorem last_gap {x : ℝ} (hx : F.e ≤ x) (i : Fin 3) : 0 < x - F.p i :=
  sub_pos.mpr ((F.pole_order.monotone (Fin.le_last i)).trans_lt (F.last_pole.trans_le hx))

private theorem Y_signs : 0 < F.Yweights 0 ∧ 0 < F.Yweights 1 ∧ F.Yweights 2 < 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := F.first_gap ⟨F.early_source.1.le, F.early_source.2.le⟩
  have hf (i : Fin 3) := F.last_gap F.last_source.le i
  unfold Yweights
  exact ⟨div_pos F.w₀ (mul_pos (hf 0) h₀),
    div_pos_of_neg_of_neg F.w₁ (mul_neg_of_pos_of_neg (hf 1) h₁),
    div_neg_of_pos_of_neg F.w₂ (mul_neg_of_pos_of_neg (hf 2) h₂)⟩

private theorem Z_signs : 0 < F.Zweights 0 ∧ F.Zweights 1 < 0 ∧ F.Zweights 2 < 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := F.middle_gap ⟨le_rfl, F.middle_source.1.le.trans F.middle_source.2.le⟩
  have hf (i : Fin 3) := F.last_gap F.last_source.le i
  unfold Zweights
  exact ⟨div_pos F.w₀ (mul_pos (hf 0) h₀),
    div_neg_of_neg_of_pos F.w₁ (mul_pos (hf 1) h₁),
    div_neg_of_pos_of_neg F.w₂ (mul_neg_of_pos_of_neg (hf 2) h₂)⟩

private theorem K_pos (i : Fin 3) : 0 < F.Kweights i := by
  obtain ⟨hb₀, hb₁, hb₂⟩ := F.first_gap ⟨F.early_source.1.le.trans F.early_source.2.le, le_rfl⟩
  obtain ⟨hc₀, hc₁, hc₂⟩ := F.middle_gap ⟨le_rfl, F.middle_source.1.le.trans F.middle_source.2.le⟩
  unfold Kweights
  fin_cases i
  · exact div_pos F.w₀ (mul_pos hc₀ hb₀)
  · exact div_pos_of_neg_of_neg F.w₁ (mul_neg_of_pos_of_neg hc₁ hb₁)
  · exact div_pos F.w₂ (mul_pos_of_neg_of_neg hc₂ hb₂)

private theorem Y_chord : (F.d - F.c) * F.Y F.z <
    (F.d - F.z) * F.Y F.c + (F.z - F.c) * F.Y F.d := by
  have hcd := F.middle_source.1.trans F.middle_source.2
  let hc : F.c ∈ Icc F.c F.d := ⟨le_rfl, hcd.le⟩
  let hz : F.z ∈ Icc F.c F.d := ⟨F.middle_source.1.le, F.middle_source.2.le⟩
  let hd : F.d ∈ Icc F.c F.d := ⟨hcd.le, le_rfl⟩
  obtain ⟨hc₀, hc₁, hc₂⟩ := F.middle_gap hc
  obtain ⟨hz₀, hz₁, hz₂⟩ := F.middle_gap hz
  obtain ⟨hd₀, hd₁, hd₂⟩ := F.middle_gap hd
  obtain ⟨hy₀, hy₁, hy₂⟩ := F.Y_signs
  apply lastWordResolvent_strict_chord F.p F.Yweights F.middle_source.1 F.middle_source.2
    (F.middle_gap_ne hc) (F.middle_gap_ne hz) (F.middle_gap_ne hd)
  intro i
  fin_cases i
  · exact div_pos hy₀ (mul_pos (mul_pos hc₀ hz₀) hd₀)
  · exact div_pos hy₁ (mul_pos (mul_pos hc₁ hz₁) hd₁)
  · exact div_pos_of_neg_of_neg hy₂ (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hc₂ hz₂) hd₂)

private theorem Z_chord : (F.b - F.a) * F.Z F.g <
    (F.b - F.g) * F.Z F.a + (F.g - F.a) * F.Z F.b := by
  have hab := F.early_source.1.trans F.early_source.2
  let ha : F.a ∈ Icc F.a F.b := ⟨le_rfl, hab.le⟩
  let hg : F.g ∈ Icc F.a F.b := ⟨F.early_source.1.le, F.early_source.2.le⟩
  let hb : F.b ∈ Icc F.a F.b := ⟨hab.le, le_rfl⟩
  obtain ⟨ha₀, ha₁, ha₂⟩ := F.first_gap ha
  obtain ⟨hg₀, hg₁, hg₂⟩ := F.first_gap hg
  obtain ⟨hb₀, hb₁, hb₂⟩ := F.first_gap hb
  obtain ⟨hz₀, hz₁, hz₂⟩ := F.Z_signs
  apply lastWordResolvent_strict_chord F.p F.Zweights F.early_source.1 F.early_source.2
    (F.first_gap_ne ha) (F.first_gap_ne hg) (F.first_gap_ne hb)
  intro i
  fin_cases i
  · exact div_pos hz₀ (mul_pos (mul_pos ha₀ hg₀) hb₀)
  · exact div_pos_of_neg_of_neg hz₁ (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha₁ hg₁) hb₁)
  · exact div_pos_of_neg_of_neg hz₂ (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha₂ hg₂) hb₂)

private theorem YZ_cross {t : ℝ} (ht : ∀ i, t ≠ F.p i) :
    (F.g - t) * (F.Y t - F.Y F.c) = (F.c - t) * (F.Z t - F.Z F.g) := by
  have hcn := F.middle_gap_ne ⟨le_rfl, F.middle_source.1.le.trans F.middle_source.2.le⟩
  have hgn := F.first_gap_ne ⟨F.early_source.1.le, F.early_source.2.le⟩
  unfold Y Z
  rw [lastWordResolvent_sub _ _ ht hcn, lastWordResolvent_sub _ _ ht hgn, mul_left_comm]
  congr 1
  unfold lastWordResolvent
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold Yweights Zweights
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem ZK_cross {t : ℝ} (ht : ∀ i, t ≠ F.p i) :
    (F.f - t) * (F.Z t - F.Z F.b) = (F.b - t) * (F.K t - F.K F.f) := by
  have hbn := F.first_gap_ne ⟨F.early_source.1.le.trans F.early_source.2.le, le_rfl⟩
  have hfn (i : Fin 3) : F.f ≠ F.p i := (sub_pos.mp (F.last_gap F.last_source.le i)).ne'
  unfold Z K
  rw [lastWordResolvent_sub _ _ ht hbn, lastWordResolvent_sub _ _ ht hfn, mul_left_comm]
  congr 1
  unfold lastWordResolvent
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold Zweights Kweights
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The one true five-row source forces both positive early
prices and both strict comparisons against the fixed late price. -/
theorem strict_prices (hY₁ : F.Y F.c < F.Y F.z) (hY₂ : F.Y F.z < F.Y F.b) :
    max 0 (F.K F.d) < min (F.K F.a) (F.K F.e) := by
  have hYd := lastWordResolvent_endpoint_lt_of_chord F.middle_source.1 F.middle_source.2 hY₁
    F.Y_chord
  have hb₀ := F.early_source.1.trans F.early_source.2
  have hbc := F.early_pole.trans F.middle_pole
  have hcd := F.middle_source.1.trans F.middle_source.2
  have hgd := F.early_source.2.trans (hbc.trans hcd)
  have hf := F.late_pole.trans (F.last_pole.trans F.last_source)
  have hZb := F.YZ_cross (F.first_gap_ne ⟨hb₀.le, le_rfl⟩)
  have hZd := F.YZ_cross (F.middle_gap_ne ⟨hcd.le, le_rfl⟩)
  have hZ₁ : F.Z F.b < F.Z F.g := by
    have hb := mul_neg_of_neg_of_pos (sub_neg.mpr F.early_source.2)
      (sub_pos.mpr (hY₁.trans hY₂))
    rw [hZb] at hb
    exact sub_neg.mp (neg_of_mul_neg_right hb (sub_pos.mpr hbc).le)
  have hZ₂ : F.Z F.g < F.Z F.d := by
    have hd := mul_neg_of_neg_of_pos (sub_neg.mpr hgd) (sub_pos.mpr hYd)
    rw [hZd] at hd
    exact sub_pos.mp (pos_of_mul_neg_right hd (sub_neg.mpr hcd).le)
  have hZa := lastWordResolvent_right_lt_of_chord F.early_source.1 F.early_source.2
    hZ₁ F.Z_chord
  have hKa := F.ZK_cross (F.first_gap_ne ⟨le_rfl, hb₀.le⟩)
  have hKd := F.ZK_cross (F.middle_gap_ne ⟨hcd.le, le_rfl⟩)
  have hK₁ : F.K F.f < F.K F.a := by
    have hp := mul_pos (sub_pos.mpr (hb₀.trans (hbc.trans (hcd.trans hf)))) (sub_pos.mpr hZa)
    rw [hKa] at hp
    exact sub_pos.mp (pos_of_mul_pos_right hp (sub_nonneg.mpr hb₀.le))
  have hK₂ : F.K F.d < F.K F.f := by
    have hp := mul_pos (sub_pos.mpr hf) (sub_pos.mpr (hZ₁.trans hZ₂))
    rw [hKd] at hp
    exact sub_neg.mp (neg_of_mul_pos_right hp (sub_neg.mpr (hbc.trans hcd)).le)
  have hKf : 0 < F.K F.f := by
    unfold K lastWordResolvent
    exact Finset.sum_pos (fun i _ ↦ div_pos (F.K_pos i) (F.last_gap F.last_source.le i))
      Finset.univ_nonempty
  have hKef : F.K F.f < F.K F.e := by
    unfold K lastWordResolvent
    apply Finset.sum_lt_sum
    · intro i _
      exact (div_lt_div_of_pos_left (F.K_pos i) (F.last_gap le_rfl i)
        (sub_lt_sub_right F.last_source _)).le
    · exact ⟨0, Finset.mem_univ _, div_lt_div_of_pos_left (F.K_pos 0) (F.last_gap le_rfl 0)
        (sub_lt_sub_right F.last_source _)⟩
  exact (max_lt hKf hK₂).trans (lt_min hK₁ hKef)

end LastWordFiveFeeChart

end SPR.N7
