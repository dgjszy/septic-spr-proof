import SPR.N7.LastWordFiveFeeOrder
import SPR.N7.LastWordDividedDifference

/-!
# The two true five-row prices as divided differences

At each reference pole the same lower even residual has the
same amplitude as the upper cubic. Cancelling their actual
factors gives the two exact distance-weighted differences.
-/

namespace SPR.N7

open Set

namespace LastWordFiveFeeChart

variable (F : LastWordFiveFeeChart)

/-- The derivative denominator of the monic reference cubic. -/
noncomputable def poleDerivative (i : Fin 3) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (F.p i - F.p j)

/-- The same three-pole sum as the explicit second divided difference. -/
theorem divDifference_eq_sum (f : ℝ → ℝ) :
    lastWordDD (F.p 0) (F.p 1) (F.p 2) f =
      ∑ i : Fin 3, f (F.p i) / F.poleDerivative i := by
  unfold lastWordDD poleDerivative
  rw [Fin.sum_univ_three]
  have h₀ : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide +kernel
  have h₁ : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide +kernel
  have h₂ : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide +kernel
  rw [h₀, h₁, h₂]
  rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]

/-- The upper contact cubic in the same physical coordinate. -/
noncomputable def P (t : ℝ) : ℝ := (t - F.a) * (t - F.b) * (t - F.e)

/-- The lower two contact factors at a true reference pole. -/
noncomputable def D (t : ℝ) : ℝ := (t - F.c) * (t - F.d)

private theorem first_fee_residue {p m A B C D E a Δ : ℝ}
    (hp : p ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0)
    (h : -(A * B * E) = C * D * a) :
    -Δ * ((A * B * E) ^ 2 / (p * m) / ((-C) * (-B)) / (-D) / (-E)) =
      Δ * (A * a / p / m) := by
  have hn : (A * B * E) ^ 2 = -(A * B * E * (C * D * a)) := by
    linear_combination -A * B * E * h
  rw [hn]
  field_simp [hp, hm, hB, hC, hD, hE]

private theorem last_fee_residue {p m A B C D E a Δ : ℝ}
    (hp : p ≠ 0) (hm : m ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : -(A * B * E) = C * D * a) :
    Δ * ((A * B * E) ^ 2 / (p * m) / ((-C) * (-B)) / (-D) / (-A)) =
      Δ * ((-E) * a / p / m) := by
  have hn : (A * B * E) ^ 2 = -(A * B * E * (C * D * a)) := by
    linear_combination -A * B * E * h
  rw [hn]
  field_simp [hp, hm, hA, hB, hC, hD]

/-- The exact two divided differences implied by the same strict
late comparison and the three equal physical spectral readouts. -/
theorem strict_divided_differences (φ : ℝ → ℝ)
    (hp : ∀ i, F.p i ≠ 0)
    (hread : ∀ i, -F.P (F.p i) = F.D (F.p i) * φ (F.p i))
    (hweight : ∀ i, F.weight i = F.P (F.p i) ^ 2 / (F.p i * F.poleDerivative i))
    (hY₁ : F.Y F.c < F.Y F.z) (hY₂ : F.Y F.z < F.Y F.b) :
    0 < lastWordDD (F.p 0) (F.p 1) (F.p 2) (fun t ↦ (t - F.a) * φ t / t) ∧
      0 < lastWordDD (F.p 0) (F.p 1) (F.p 2) (fun t ↦ (F.e - t) * φ t / t) := by
  have hab := F.early_source.1.trans F.early_source.2
  have hcd := F.middle_source.1.trans F.middle_source.2
  have hbc := F.early_pole.trans F.middle_pole
  have hnₐ := F.first_gap_ne ⟨le_rfl, hab.le⟩
  have hnᵦ := F.first_gap_ne ⟨hab.le, le_rfl⟩
  have hnC := F.middle_gap_ne ⟨le_rfl, hcd.le⟩
  have hnd := F.middle_gap_ne ⟨hcd.le, le_rfl⟩
  have hnₑ (i : Fin 3) : F.e ≠ F.p i := (sub_pos.mp (F.last_gap le_rfl i)).ne'
  have hne (i : Fin 3) : F.poleDerivative i ≠ 0 := by
    unfold poleDerivative
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (F.pole_order.injective.ne ((Finset.mem_erase.mp hj).1.symm))
  have hpairs := F.strict_prices hY₁ hY₂
  have hlate : F.K F.d < F.K F.e :=
    (le_max_right _ _).trans_lt (hpairs.trans_le (min_le_right _ _))
  have hearly : F.K F.d < F.K F.a :=
    (le_max_right _ _).trans_lt (hpairs.trans_le (min_le_left _ _))
  have heq₁ : F.K F.e - F.K F.d = (F.e - F.d) *
      lastWordDD (F.p 0) (F.p 1) (F.p 2) (fun t ↦ (t - F.a) * φ t / t) := by
    unfold K
    rw [lastWordResolvent_sub _ _ hnₑ hnd, F.divDifference_eq_sum]
    unfold lastWordResolvent
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := hread i
    unfold P D at h
    unfold Kweights
    dsimp only
    rw [hweight i]
    unfold P
    have he := first_fee_residue (Δ := F.e - F.d) (hp i) (hne i)
      (sub_ne_zero.mpr (hnᵦ i).symm) (sub_ne_zero.mpr (hnC i).symm)
      (sub_ne_zero.mpr (hnd i).symm) (sub_ne_zero.mpr (hnₑ i).symm) h
    simpa only [neg_sub] using he
  have heq₂ : F.K F.a - F.K F.d = (F.d - F.a) *
      lastWordDD (F.p 0) (F.p 1) (F.p 2) (fun t ↦ (F.e - t) * φ t / t) := by
    unfold K
    rw [lastWordResolvent_sub _ _ hnₐ hnd, F.divDifference_eq_sum]
    unfold lastWordResolvent
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := hread i
    unfold P D at h
    unfold Kweights
    dsimp only
    rw [hweight i]
    unfold P
    have he := last_fee_residue (Δ := F.d - F.a) (hp i) (hne i)
      (sub_ne_zero.mpr (hnₐ i).symm) (sub_ne_zero.mpr (hnᵦ i).symm)
      (sub_ne_zero.mpr (hnC i).symm) (sub_ne_zero.mpr (hnd i).symm) h
    simpa only [neg_sub] using he
  have hd := sub_pos.mpr hlate
  have ha := sub_pos.mpr hearly
  rw [heq₁] at hd
  rw [heq₂] at ha
  exact ⟨pos_of_mul_pos_right hd (sub_nonneg.mpr (F.late_pole.trans F.last_pole).le),
    pos_of_mul_pos_right ha (sub_nonneg.mpr (hab.trans (hbc.trans hcd)).le)⟩

end LastWordFiveFeeChart

end SPR.N7
