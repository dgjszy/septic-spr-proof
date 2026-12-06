import SPR.N7.LastWordZeroConstantActualFlat
import SPR.N7.LastWordZeroConstantEarlySquare
import SPR.N7.LastWordFlatLateCompanion

/-!
# The actual zero-constant flat chart retains both strict early tests

The true first square zero and the strict original head price give
the pole bounds in the same flat chart. The ordinary nonnegative
quadratic width gives the sign of the same affine late tilt.
-/

namespace SPR.N7

open Polynomial

/-- Both strict quantitative conclusions hold for the two flat pole
parameters read from the original zero-constant spectrum. -/
theorem LastWordZeroConstantFactor.flat_pole_bounds {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {N : LastWordZeroConstantChart p x} (F : LastWordZeroConstantFactor N)
    (hx : StrictMono x) (hx₀ : 0 < x 0) (hp : StrictMono p) (hp₀ : 0 < p 0)
    (hps : p 0 < x 0) (hap : x 1 < p 1) (hpd : p 1 < x 4) (hep : x 5 < p 2) :
    let u (i : Fin 3) := lastWordFlatPole N.center (p i / N.scale)
    3 < (u 1) ^ 2 ∧ ((u 1) ^ 2 ≤ 25 / 4 → 2 < (u 0 * u 1) * (u 1) ^ 2) := by
  let T := N.center
  let u (i : Fin 3) := lastWordFlatPole T (p i / N.scale)
  let a (i : Fin 7) := lastWordFlatFrequency T (x i / N.scale)
  let h := lastWordCayleyCoordinate T 0
  let S := (directPhysicalPair h F.σ F.δ).1
  let D := (directPhysicalPair h F.σ F.δ).2
  let q := lastWordCayleyCoordinate 0 (a 0)
  let k := u 0 * u 1 * u 2
  let M := (lastWordFlatFrequency T (p 0 / N.scale) + lastWordFlatFrequency T (p 1 / N.scale) +
    lastWordFlatFrequency T (p 2 / N.scale) + (k - k⁻¹)) / 2
  have hpp (i : Fin 3) : 0 < p i / N.scale :=
    div_pos (hp₀.trans_le (hp.monotone (Fin.zero_le i))) N.scale_pos
  have hxx (i : Fin 7) : 0 < x i / N.scale :=
    div_pos (hx₀.trans_le (hx.monotone (Fin.zero_le i))) N.scale_pos
  have hpp₁ {i j : Fin 3} (hij : i < j) : p i / N.scale < p j / N.scale :=
    div_lt_div_of_pos_right (hp hij) N.scale_pos
  have huu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have huq : u 0 < q := lastWordCayleyCoordinate_strictMono 0
    (lastWordFlatFrequency_strictMonoOn T (hpp 0) (hxx 0) (div_lt_div_of_pos_right hps N.scale_pos))
  have hqv : q < u 1 := lastWordCayleyCoordinate_strictMono 0
    (lastWordFlatFrequency_strictMonoOn T (hxx 0) (hpp 1)
      (div_lt_div_of_pos_right ((hx (by decide : (0 : Fin 7) < 1)).trans hap) N.scale_pos))
  have hvw : u 1 < u 2 := lastWordCayleyCoordinate_strictMono 0
    (lastWordFlatFrequency_strictMonoOn T (hpp 1) (hpp 2) (hpp₁ (by decide)))
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hw := lastWordFlat_pole_readout hh
    (lastWordCayleyCoordinate_strictMono T (hpp 2))
  have hA : T = h⁻¹ - h := by
    have hf : lastWordCayleyFrequency T h = 0 := lastWordCayleyFrequency_coordinate _ _
    unfold lastWordCayleyFrequency at hf
    linarith only [hf]
  have hu' : u 2 = directFlatParameter h (lastWordCayleyCoordinate T (p 2 / N.scale)) := by
    dsimp only at hw
    rw [← hA, lastWordCayleyFrequency_coordinate] at hw
    exact hw
  have hwT : h * u 2 < 1 := by
    rw [hu']
    have he := (directFlatParameter_mem hh (lastWordCayleyCoordinate_strictMono T (hpp 2))).2
    have hn := mul_lt_mul_of_pos_left he hh
    rwa [mul_inv_cancel₀ hh.ne'] at hn
  have he (t : ℝ) : lastWordFlatPole T t - (lastWordFlatPole T t)⁻¹ = lastWordFlatFrequency T t := by
    simpa only [lastWordCayleyFrequency, zero_add] using
      lastWordCayleyFrequency_coordinate 0 (lastWordFlatFrequency T t)
  have ha : a 0 = q - q⁻¹ := (he _).symm
  have hM' : 2 * M = (u 0 - (u 0)⁻¹) + (u 1 - (u 1)⁻¹) + (u 2 - (u 2)⁻¹) + (k - k⁻¹) := by
    rw [show u 0 - (u 0)⁻¹ = _ from he _, show u 1 - (u 1)⁻¹ = _ from he _,
      show u 2 - (u 2)⁻¹ = _ from he _]
    unfold M
    ring
  have hM : a 0 < M :=
    (lastWordFlat_physical_heights (hpp 0) (hpp₁ (by decide)) (hpp₁ (by decide))
      (hxx 0) (hxx 6) N.head_prices.1 N.head_prices.2).1
  obtain ⟨hS, hD, hDh, ha₀, _, hz, _⟩ := F.actual_flat_spectra hx hx₀ hp hp₀ hps hap hpd hep
  obtain ⟨hδ, _, _⟩ := F.ordinary_readings N.width_pos
  obtain ⟨_, hσ, _, _⟩ := F.actual_early_angles hx hx₀ hp hp₀ hps hap hpd hep
  have hEnd : 0 ≤ h ^ 2 - h * S + D := zeroConstantPair_negative_endpoint_nonneg hh hσ hδ
  exact zeroConstant_first_two_pole_readings (huu 0) huq hqv hvw hh hwT hS hD hDh hEnd ha ha₀ hM hM' hz

/-- The same ordinary quadratic coefficient makes the flat residual
nonnegative until the actual cutoff. -/
theorem LastWordZeroConstantFactor.flat_tilt_nonneg {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {N : LastWordZeroConstantChart p x} (F : LastWordZeroConstantFactor N)
    (hx : StrictMono x) (hx₀ : 0 < x 0) (hp : StrictMono p) (hp₀ : 0 < p 0)
    (hps : p 0 < x 0) (hap : x 1 < p 1) (hpd : p 1 < x 4) (hep : x 5 < p 2)
    {t : ℝ} (ht : t ≤ N.center) :
    let h := lastWordCayleyCoordinate N.center 0
    let S := (directPhysicalPair h F.σ F.δ).1
    let D := (directPhysicalPair h F.σ F.δ).2
    0 ≤ directResidualG (-S) D 0 t := by
  let T := N.center
  let h := lastWordCayleyCoordinate T 0
  let u (i : Fin 3) := lastWordCayleyCoordinate T (p i / N.scale)
  let μ := (1 + N.amp) ^ 2 * u 0 * u 1 * u 2 * h
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hμ : 0 < μ := mul_pos
    (mul_pos (mul_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one N.amp_pos))
      (hu 0)) (hu 1)) (hu 2)) hh
  have hT : T = directPhysicalEndpoint h := by
    have h := lastWordCayleyFrequency_coordinate T 0
    change T + (lastWordCayleyCoordinate T 0) - (lastWordCayleyCoordinate T 0)⁻¹ = 0 at h
    unfold directPhysicalEndpoint
    linarith only [h]
  obtain ⟨hδ, _, _⟩ := F.ordinary_readings N.width_pos
  obtain ⟨_, hσ, _, _⟩ := F.actual_early_angles hx hx₀ hp hp₀ hps hap hpd hep
  obtain ⟨hS, hD, _, _⟩ := F.actual_flat_spectra hx hx₀ hp hp₀ hps hap hpd hep
  have hW : N.width = C μ * directResidualWidthShape (directPhysicalEndpoint h)
      (directPhysicalEndpoint h) F.δ F.σ := by
    have h := F.width
    change _ = C μ * directResidualWidthShape T T F.δ F.σ at h
    simpa only [← hT] using h
  have he := zeroConstantFlatWidth_endpoint_bound hh hσ hδ hμ hW N.width_degree
    N.width_constant (N.width_nonneg 2)
  rw [← hT] at he
  exact zeroConstant_flat_tilt_nonneg hS hD N.center_pos ht he

end SPR.N7
