import SPR.N7.LastWordFiveDDPrices

/-!
# The third divided difference on the actual five lower rows

The positive early residue price is the second divided difference
of the actual late and final factors times the same residual
distance. Each of the three identities retains its original pole.
-/

namespace SPR.N7.LastWordFiveFeeChart

variable (F : LastWordFiveFeeChart)

/-- The true early price equals the third distance divided difference. -/
theorem third_divided_difference (φ : ℝ → ℝ)
    (hp : ∀ i, F.p i ≠ 0)
    (hread : ∀ i, -F.P (F.p i) = F.D (F.p i) * φ (F.p i))
    (hweight : ∀ i, F.weight i = F.P (F.p i) ^ 2 / (F.p i * F.poleDerivative i))
    (hY₁ : F.Y F.c < F.Y F.z) (hY₂ : F.Y F.z < F.Y F.b) :
    0 < lastWordDD (F.p 0) (F.p 1) (F.p 2) (fun t ↦ (F.e - t) * (F.d - t) * φ t / t) := by
  have hK : 0 < F.K F.a := (le_max_left _ _).trans_lt
    ((F.strict_prices hY₁ hY₂).trans_le (min_le_left _ _))
  have hfirst := F.early_source.1.trans F.early_source.2
  have hmid := F.middle_source.1.trans F.middle_source.2
  have ha := F.first_gap_ne ⟨le_rfl, hfirst.le⟩
  have hb := F.first_gap_ne ⟨hfirst.le, le_rfl⟩
  have hc := F.middle_gap_ne ⟨le_rfl, hmid.le⟩
  have hne (i : Fin 3) : F.poleDerivative i ≠ 0 := by
    unfold poleDerivative
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (F.pole_order.injective.ne ((Finset.mem_erase.mp hj).1.symm))
  have he : F.K F.a =
      lastWordDD (F.p 0) (F.p 1) (F.p 2) (fun t ↦ (F.e - t) * (F.d - t) * φ t / t) := by
    unfold K lastWordResolvent
    rw [F.divDifference_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold Kweights
    rw [hweight]
    let p := F.p i
    let A := p - F.a
    let B := p - F.b
    let C := p - F.c
    let D := p - F.d
    let E := p - F.e
    have h := hread i
    change -(A * B * E) = C * D * φ p at h
    simp only [P, ← neg_sub (F.p i)]
    change (A * B * E) ^ 2 / (p * F.poleDerivative i) / ((-C) * (-B)) / (-A) =
      (-E) * (-D) * φ p / p / F.poleDerivative i
    have hA : A ≠ 0 := sub_ne_zero.mpr (ha i).symm
    have hB : B ≠ 0 := sub_ne_zero.mpr (hb i).symm
    have hC : C ≠ 0 := sub_ne_zero.mpr (hc i).symm
    have hs : (A * B * E) ^ 2 = -(A * B * E) * (C * D * φ p) := by
      linear_combination -(A * B * E) * h
    rw [hs]
    field_simp [hp i, hne i, hA, hB, hC] <;> ring
  rwa [← he]

end SPR.N7.LastWordFiveFeeChart
