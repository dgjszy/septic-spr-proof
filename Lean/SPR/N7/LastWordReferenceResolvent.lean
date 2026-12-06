import SPR.N7.LastWordFiveDDPrices
import SPR.N7.SinglePoleWidthInterpolation
import SPR.General.RadiusBound.PartialFractions

/-!
# The exact reference resolvent of the same physical source

Interpolation of the actual quadratic reference odd axis
gives its three residues. The physical identities identify
each residue with the same upper spectral value and original
source odd axis, so the strict reference windows pay both
of the first two resolvent prices.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

/-- The rational reference has the exact three physical
pole residues with their same derivative denominators. -/
theorem lastWord_reference_resolvent {p : Fin 3 → ℝ} (hp : Function.Injective p)
    {C₀ : ℝ[X]} (hC : C₀.natDegree ≤ 2) {t : ℝ} (ht : ∀ i, t ≠ p i) :
    C₀.eval t / (nodeProduct p).eval t =
      lastWordResolvent p (fun i ↦ C₀.eval (p i) / (nodeOmit p i).eval (p i)) t := by
  have hT : (nodeProduct p).eval t ≠ 0 := by
    rw [nodeProduct, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa only [eval_sub, eval_X, eval_C] using (sub_ne_zero.mpr (ht i))
  have hF (i : Fin 3) : (nodeOmit p i).eval t / (nodeProduct p).eval t = (t - p i)⁻¹ := by
    have h := congrArg (eval t) (nodeOmit_factor p i)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h
    field_simp [hT, sub_ne_zero.mpr (ht i)]
    linear_combination h
  conv_lhs => rw [threePole_interpolation hp hC]
  rw [eval_finsetSum, Finset.sum_div]
  unfold lastWordResolvent
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, mul_div_assoc, hF i]
  rfl

namespace LastWordFiveFeeChart

variable (F : LastWordFiveFeeChart)

/-- The actual common lower odd source factor at the chosen point. -/
noncomputable def lowerOdd (t : ℝ) : ℝ := (F.g - t) * (F.z - t) * (F.f - t)

/-- The pole derivative readout agrees with the finite omitted
factor of the same reference polynomial. -/
theorem poleDerivative_eval (i : Fin 3) :
    F.poleDerivative i = (nodeOmit F.p i).eval (F.p i) := by
  unfold poleDerivative nodeOmit
  rw [eval_prod]
  simp only [eval_sub, eval_C, eval_X]

/-- The strict reference signs on the same two endpoints
give both exact initial price inequalities. -/
theorem Y_price_of_actual_reference {Q : ℝ[X]} {γ : ℝ}
    (hγ : 0 < γ) (hQ : Q.natDegree ≤ 2)
    (hp : ∀ i, F.p i ≠ 0)
    (hweight : ∀ i, F.weight i = F.P (F.p i) ^ 2 / (F.p i * F.poleDerivative i))
    (hspec : ∀ i, γ * F.P (F.p i) ^ 2 = F.p i * Q.eval (F.p i) * F.lowerOdd (F.p i))
    (hb : 0 < Q.eval F.b / (nodeProduct F.p).eval F.b)
    (hc : Q.eval F.c / (nodeProduct F.p).eval F.c < 0) :
    F.Y F.c < F.Y F.z ∧ F.Y F.z < F.Y F.b := by
  have hab := F.early_source.1.trans F.early_source.2
  have hcd := F.middle_source.1.trans F.middle_source.2
  have hbc := F.early_pole.trans F.middle_pole
  have hnᵦ := F.first_gap_ne ⟨hab.le, le_rfl⟩
  have hnC := F.middle_gap_ne ⟨le_rfl, hcd.le⟩
  have hnz := F.middle_gap_ne ⟨F.middle_source.1.le, F.middle_source.2.le⟩
  have hng := F.first_gap_ne ⟨F.early_source.1.le, F.early_source.2.le⟩
  have hnf (i : Fin 3) := (sub_pos.mp (F.last_gap F.last_source.le i)).ne'
  have hres (i : Fin 3) :
      F.Yweights i / (F.z - F.p i) =
        (Q.eval (F.p i) / (nodeOmit F.p i).eval (F.p i)) / γ := by
    unfold Yweights
    rw [hweight i, F.poleDerivative_eval]
    have hn := nodeOmit_eval_ne_zero F.pole_order.injective i
    field_simp [hp i, hn, hγ.ne', sub_ne_zero.mpr (hnz i), sub_ne_zero.mpr (hng i),
      sub_ne_zero.mpr (hnf i)]
    simpa only [lowerOdd, mul_assoc, mul_left_comm, mul_comm] using hspec i
  have he (t : ℝ) (ht : ∀ i, t ≠ F.p i) :
      F.Y t - F.Y F.z =
        (F.z - t) * (Q.eval t / (nodeProduct F.p).eval t) / γ := by
    unfold Y
    rw [lastWordResolvent_sub _ _ ht hnz,
      lastWord_reference_resolvent F.pole_order.injective hQ ht, mul_div_assoc]
    congr 1
    unfold lastWordResolvent
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [hres]
    ring
  have h₁ := he F.c hnC
  have h₂ := he F.b hnᵦ
  have hzC := F.middle_source.1
  have hzB := hbc.trans hzC
  have hneg : F.Y F.c - F.Y F.z < 0 := by
    rw [h₁]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hzC) hc) hγ
  have hpos : 0 < F.Y F.b - F.Y F.z := by
    rw [h₂]
    exact div_pos (mul_pos (sub_pos.mpr hzB) hb) hγ
  exact ⟨sub_neg.mp hneg, sub_pos.mp hpos⟩

end LastWordFiveFeeChart

end SPR.N7
