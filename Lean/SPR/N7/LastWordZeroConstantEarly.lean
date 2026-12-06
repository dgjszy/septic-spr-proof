import SPR.N7.LastWordZeroConstantContactRatios

/-!
# The actual two early roots share the same zero-constant angular bound

The first late square contact rejects the large pair branch.
The two original early square contacts then satisfy their exact
strict angular inequality without moving any physical positions.
-/

namespace SPR.N7

/-- The common zero-constant ordinary width forces the small pair
and both actual early angular bounds. -/
theorem LastWordZeroConstantFactor.actual_early_angles {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {N : LastWordZeroConstantChart p x} (D : LastWordZeroConstantFactor N)
    (hx : StrictMono x) (hx₀ : 0 < x 0) (hp : StrictMono p) (hp₀ : 0 < p 0)
    (hps : p 0 < x 0) (hap : x 1 < p 1) (hpd : p 1 < x 4) (hep : x 5 < p 2) :
    let h := lastWordCayleyCoordinate N.center 0
    let u := fun i ↦ lastWordCayleyCoordinate N.center (p i / N.scale)
    let q := fun i ↦ lastWordCayleyCoordinate N.center (x i / N.scale)
    D.δ < 1 ∧ D.σ ≤ 0 ∧
      (1 < directCayley h (q 0) * directCayley (u 0) (q 0) ∧ 1 < q 0) ∧
      (1 < directCayley h (q 1) * directCayley (u 0) (q 1) ∧ 1 < q 1) := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let u (i : Fin 3) := lastWordCayleyCoordinate A (p i / N.scale)
  let q (i : Fin 7) := lastWordCayleyCoordinate A (x i / N.scale)
  have hh : 0 < h := lastWordCayleyCoordinate_pos A 0
  have hA : A = h⁻¹ - h := by
    have hf : lastWordCayleyFrequency A h = 0 := lastWordCayleyFrequency_coordinate _ _
    unfold lastWordCayleyFrequency at hf
    linarith only [hf]
  have hh₁ : h < 1 := by
    have hA' : 0 < h⁻¹ - h := hA ▸ N.center_pos
    by_contra! hn
    have hinv := (inv_le_one₀ hh).mpr hn
    linarith only [hA', hn, hinv]
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hq (i : Fin 7) : 0 < q i := lastWordCayleyCoordinate_pos _ _
  have huo : StrictMono u := fun _ _ hi ↦ lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right (hp hi) N.scale_pos)
  have hqo : StrictMono q := fun _ _ hi ↦ lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right (hx hi) N.scale_pos)
  have hhu : h < u 0 := lastWordCayleyCoordinate_strictMono A (div_pos hp₀ N.scale_pos)
  have hhq (i : Fin 7) : h < q i := lastWordCayleyCoordinate_strictMono A
    (div_pos (hx₀.trans_le (hx.monotone (Fin.zero_le i))) N.scale_pos)
  have hps' : u 0 < q 0 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right hps N.scale_pos)
  have hap' : q 1 < u 1 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right hap N.scale_pos)
  have hpd' : u 1 < q 4 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right hpd N.scale_pos)
  have hep' : q 5 < u 2 := lastWordCayleyCoordinate_strictMono A
    (div_lt_div_of_pos_right hep N.scale_pos)
  obtain ⟨hδ, hW, hprod⟩ := D.ordinary_readings N.width_pos
  have hW' : 2 * D.δ * (h⁻¹ - h) ≤ D.σ * (D.δ - 1) := hA ▸ hW
  let P (t : ℝ) := (t ^ 2 + D.σ * t + D.δ) / (1 - D.σ * t + D.δ * t ^ 2)
  have hpq (i : Fin 7) : 0 < P (q i) := by
    obtain ⟨ha, hb⟩ := zeroConstant_residual_products_pos hh hδ hprod (hhq i)
    exact div_pos ha hb
  have hratio (i : Fin 7) (ε : Bool)
      (he : let t := lastWordCayleyFrequency A (q i)
        if ε then (t - x 0 / N.scale) * (t - x 1 / N.scale) * (t - x 6 / N.scale) = 0
        else (t - x 4 / N.scale) * (t - x 5 / N.scale) = 0) :
      directCayley h (q i) * directCayley (u 0) (q i) * P (q i) *
        (directCayley (u 1) (q i) * directCayley (u 2) (q i)) = if ε then 1 else -1 :=
    lastWord_factor_ratio_of_den_ne N.amp_pos (hq i) (hu 0) (hu 1) (hu 2) hh
      (zeroConstant_residual_products_pos hh hδ hprod (hhq i)).2.ne' D.factor ε he
  have hfreq (i : Fin 7) : lastWordCayleyFrequency A (q i) = x i / N.scale :=
    lastWordCayleyFrequency_coordinate _ _
  have hδlt : D.δ < 1 := by
    have he := hratio 4 false (by simp only [Bool.false_eq_true, if_false, hfreq, sub_self, zero_mul])
    apply zeroConstant_pair_lt_one hh hh₁ hhu (huo (by decide)) hpd'
      ((hqo (by decide : (4 : Fin 7) < 5)).trans hep') hδ hW' hprod
    simp only [Bool.false_eq_true, if_false] at he
    linear_combination -he
  have hσ : D.σ ≤ 0 :=
    nonpos_of_mul_nonneg_left
      ((mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ) N.center_pos.le).trans hW)
      (sub_neg.mpr hδlt)
  have hP' (i : Fin 7) : P (q i) ≤ (q i) ^ 2 := by
    have ht : -A < q i - (q i)⁻¹ := by
      have hp : 0 < x i := hx₀.trans_le (hx.monotone (Fin.zero_le i))
      have hf := hfreq i
      unfold lastWordCayleyFrequency at hf
      linarith only [hf, div_pos hp N.scale_pos]
    exact zeroConstant_small_pair_le_sq N.center_pos hδ hδlt hW (hq i) ht
      (zeroConstant_residual_products_pos hh hδ hprod (hhq i)).2
  have hearly (i : Fin 7) (hi : i ≤ 1)
      (he : i = 0 ∨ i = 1) :
      1 < directCayley h (q i) * directCayley (u 0) (q i) ∧ 1 < q i := by
    have hq₀ : u 0 < q i := hps'.trans_le (hqo.monotone (Fin.zero_le i))
    have hq₁ : q i < u 1 := (hqo.monotone hi).trans_lt hap'
    have he' := hratio i true (by
      simp only [if_true, hfreq]
      rcases he with rfl | rfl <;> simp only [sub_self, zero_mul, mul_zero])
    apply zeroConstant_early_angle hh hhu hq₀ hq₁ (huo (by decide : (1 : Fin 3) < 2)) (hpq i) (hP' i)
    simp only [if_true] at he'
    linear_combination he'
  exact ⟨hδlt, hσ, hearly 0 (by decide) (Or.inl rfl), hearly 1 le_rfl (Or.inr rfl)⟩

end SPR.N7
