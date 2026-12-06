import SPR.N7.LastWordZeroConstantFlatReadings
import SPR.N7.LastWordFlatPolynomialFactors
import SPR.N7.LastWordZeroConstantShortReturn

/-!
# The genuine zero-constant spectrum pays its short-window price

All five contact factors and both strict pole readings come from
the same physical chart. The short proof uses their exact polynomial
factors, including the common leading amplitude.
-/

namespace SPR.N7

/-- The actual zero-constant width yields the full strict secular
bound at the short late contact of the same five-row spectrum. -/
theorem LastWordZeroConstantFactor.flat_short_fee {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {C : LastWordZeroConstantChart p x} (F : LastWordZeroConstantFactor C)
    (hp : StrictMono p) (hx : StrictMono x) (hp₀ : 0 < p 0) (hx₀ : 0 < x 0)
    (hps : p 0 < x 0) (hay : x 1 < p 1) (hpd : p 1 < x 4) (hez : x 5 < p 2) :
    let u (i : Fin 3) := lastWordFlatPole C.center (p i / C.scale)
    let q (i : Fin 3) := lastWordFlatFrequency C.center (p i / C.scale)
    let t (i : Fin 7) := lastWordFlatFrequency C.center (x i / C.scale)
    let S := lastWordFlatAmplitude
    let H := lastWordFlatLateHeight 1 (q 0) (t 0) (t 1)
    let a := (S (q 1) - S (q 0)) / (q 1 - q 0)
    let l := S (q 0) + a * (t 4 - q 0)
    let j := ((S (q 2) - S (q 1)) / (q 2 - q 1) - a) / (q 2 - q 0)
    let J := j * (t 4 - q 0) * (t 4 - q 1) / l
    t 4 ≤ u 0 + u 1 → 0 < t 0 ∧ 0 < l ∧ 0 < J ∧ J < 1 - H (q 1) / H (t 4) := by
  let u (i : Fin 3) := lastWordFlatPole C.center (p i / C.scale)
  let q (i : Fin 3) := lastWordFlatFrequency C.center (p i / C.scale)
  let t (i : Fin 7) := lastWordFlatFrequency C.center (x i / C.scale)
  let S := lastWordFlatAmplitude
  let H := lastWordFlatLateHeight 1 (q 0) (t 0) (t 1)
  let a := (S (q 1) - S (q 0)) / (q 1 - q 0)
  let l := S (q 0) + a * (t 4 - q 0)
  let j := ((S (q 2) - S (q 1)) / (q 2 - q 1) - a) / (q 2 - q 0)
  let J := j * (t 4 - q 0) * (t 4 - q 1) / l
  change t 4 ≤ u 0 + u 1 → 0 < t 0 ∧ 0 < l ∧ 0 < J ∧ J < 1 - H (q 1) / H (t 4)
  intro hN
  have hf {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      lastWordFlatFrequency C.center (a / C.scale) < lastWordFlatFrequency C.center (b / C.scale) :=
    lastWordFlatFrequency_strictMonoOn C.center (div_pos ha C.scale_pos)
      (div_pos (ha.trans hab) C.scale_pos) (div_lt_div_of_pos_right hab C.scale_pos)
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hu₀₁ : u 0 < u 1 := lastWordCayleyCoordinate_strictMono 0 (hf hp₀ (hp (by decide)))
  have hu₁₂ : u 1 < u 2 := lastWordCayleyCoordinate_strictMono 0
    (hf (hp₀.trans (hp (by decide : (0 : Fin 3) < 1))) (hp (by decide)))
  have hr (i : Fin 3) : q i = u i - (u i)⁻¹ := by
    simpa only [lastWordCayleyFrequency, zero_add] using
      (lastWordCayleyFrequency_coordinate 0 (q i)).symm
  have hx' : StrictMono t := fun i _ hij ↦ hf (hx₀.trans_le (hx.monotone (Fin.zero_le i))) (hx hij)
  have hps' : q 0 < t 0 := hf hp₀ hps
  have hay' : t 1 < q 1 := hf (hx₀.trans (hx (by decide : (0 : Fin 7) < 1))) hay
  have hyd' : q 1 < t 4 := hf (hp₀.trans (hp (by decide : (0 : Fin 3) < 1))) hpd
  obtain ⟨hR, hprod⟩ := F.flat_pole_bounds hx hx₀ hp hp₀ hps hay hpd hez
  obtain ⟨_, hD, _, hS₀, _, hP₀, hP₁, hP₆, hD₄, hD₅⟩ :=
    F.actual_flat_spectra hx hx₀ hp hp₀ hps hay hpd hez
  obtain ⟨hDshape, hPshape⟩ := zeroConstantFlatSpectra_exact_factors hD
    (hx' (by decide : (0 : Fin 7) < 1)) (hx' (by decide : (1 : Fin 7) < 6))
    (hx' (by decide : (4 : Fin 7) < 5)) hP₀ hP₁ hP₆ hD₄ hD₅
  let W := (directPhysicalPair (lastWordCayleyCoordinate C.center 0) F.σ F.δ).1
  have h₀ := zeroConstantFlatSpectra_first_pole (u := u 0) (v := u 1) (w := u 2) (S := W) (hu 0) hD
  have h₁ := zeroConstantFlatSpectra_middle_pole (u := u 0) (v := u 1) (w := u 2) (S := W) (hu 1) hD
  have hX := zeroConstantFlatSpectra_pole_distance hD hDshape hPshape h₀
  have hY := zeroConstantFlatSpectra_pole_distance hD hDshape hPshape h₁
  have he₀ : (t 0 - q 0) * (t 1 - q 0) * (t 6 - q 0) =
      (t 4 - q 0) * (t 5 - q 0) * S (q 0) := by
    rw [hr 0]
    linear_combination hX
  have he₁ : (q 1 - t 0) * (q 1 - t 1) * (t 6 - q 1) =
      (t 4 - q 1) * (t 5 - q 1) * S (q 1) := by
    rw [hr 1]
    linear_combination hY
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  rw [hr0] at hps' he₀
  rw [hr1] at hay' hyd' he₁
  have hFee := zeroConstant_flat_short_return (hu 0) hu₀₁ hu₁₂ hR hprod hps'
    (hx' (by decide : (0 : Fin 7) < 1)) hay' hyd' hN (hx' (by decide : (4 : Fin 7) < 5))
    (hx' (by decide : (5 : Fin 7) < 6)) zero_lt_one (by simpa only [one_mul] using he₀)
    (by simpa only [one_mul] using he₁)
  have hRatio := lastWordFlat_actual_height_ratio (by norm_num : (0 : ℝ) < 1)
    (hf hp₀ hps) (hx' (by decide : (0 : Fin 7) < 1))
    (hf (hx₀.trans (hx (by decide : (0 : Fin 7) < 1))) hay)
    (hf (hp₀.trans (hp (by decide : (0 : Fin 3) < 1))) hpd)
  have hRatio' : H (q 1) / H (t 4) = S (t 4) ^ 2 / S (q 1) ^ 2 /
      (((t 4 - t 0) * (t 4 - t 1) / (t 4 - q 0)) /
        ((q 1 - t 0) * (q 1 - t 1) / (q 1 - q 0))) := by
    simpa only [S, lastWordFlatAmplitude, mul_one] using hRatio
  have hS₀' : 2 * u 0 < t 0 := hS₀
  refine ⟨(mul_pos (by norm_num : (0 : ℝ) < 2) (hu 0)).trans hS₀', ?_⟩
  rw [hRatio']
  dsimp only [J, l, j, a]
  rw [hr0, hr1, hr2]
  exact hFee

end SPR.N7
