import SPR.N7.LastWordZeroConstantEarly
import SPR.N7.LastWordZeroConstantEarlyFlat
import SPR.N7.LastWordZeroConstantFlatRatio
import SPR.N7.LastWordZeroConstantFlatSpectrum
import SPR.N7.LastWordFlatParameterIdentity

/-!
# The same five lower contacts on the complete zero-constant flat chart

Both ordinary polynomials are recovered from the original spectrum.
Their leading coefficients have fixed opposing signs, and their zeros
are the five ordered contacts of the original box.
-/

namespace SPR.N7

open Polynomial

/-- The true physical chart supplies both factors and both early angles
without changing any of the reference poles or contact positions. -/
theorem LastWordZeroConstantFactor.actual_flat_spectra {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {N : LastWordZeroConstantChart p x} (F : LastWordZeroConstantFactor N)
    (hx : StrictMono x) (hx₀ : 0 < x 0) (hp : StrictMono p) (hp₀ : 0 < p 0)
    (hps : p 0 < x 0) (hap : x 1 < p 1) (hpd : p 1 < x 4) (hep : x 5 < p 2) :
    let A := N.center
    let h := lastWordCayleyCoordinate A 0
    let u (i : Fin 3) := lastWordFlatPole A (p i / N.scale)
    let a (i : Fin 7) := lastWordFlatFrequency A (x i / N.scale)
    let S := (directPhysicalPair h F.σ F.δ).1
    let D := (directPhysicalPair h F.σ F.δ).2
    let P := zeroConstantFlatSpectra (u 0) (u 1) (u 2) S D
    0 ≤ S ∧ 0 ≤ D ∧ D ≤ h ^ 2 ∧
      2 * u 0 < a 0 ∧ 2 * u 0 < a 1 ∧
      P.2.eval (a 0) = 0 ∧ P.2.eval (a 1) = 0 ∧ P.2.eval (a 6) = 0 ∧
      P.1.eval (a 4) = 0 ∧ P.1.eval (a 5) = 0 := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let P₀ (i : Fin 3) := p i / N.scale
  let X₀ (i : Fin 7) := x i / N.scale
  let v (i : Fin 3) := lastWordCayleyCoordinate A (P₀ i)
  let z (i : Fin 7) := lastWordCayleyCoordinate A (X₀ i)
  let u (i : Fin 3) := lastWordFlatPole A (P₀ i)
  let a (i : Fin 7) := lastWordFlatFrequency A (X₀ i)
  let S := (directPhysicalPair h F.σ F.δ).1
  let D := (directPhysicalPair h F.σ F.δ).2
  let P := zeroConstantFlatSpectra (u 0) (u 1) (u 2) S D
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hA : A = h⁻¹ - h := by
    have hf : lastWordCayleyFrequency A h = 0 := lastWordCayleyFrequency_coordinate _ _
    unfold lastWordCayleyFrequency at hf
    linarith only [hf]
  have hh₁ : h < 1 := by
    by_contra! hn
    have hhA : 0 < A := N.center_pos
    linarith only [hA, hhA, hn, (inv_le_one₀ hh).mpr hn]
  have hpo (i : Fin 3) : 0 < P₀ i :=
    div_pos (hp₀.trans_le (hp.monotone (Fin.zero_le i))) N.scale_pos
  have hxo (i : Fin 7) : 0 < X₀ i :=
    div_pos (hx₀.trans_le (hx.monotone (Fin.zero_le i))) N.scale_pos
  have hv (i : Fin 3) : h < v i := lastWordCayleyCoordinate_strictMono A (hpo i)
  have hz (i : Fin 7) : h < z i := lastWordCayleyCoordinate_strictMono A (hxo i)
  have hc {t : ℝ} (ht : 0 < t) :
      lastWordFlatPole A t = directFlatParameter h (lastWordCayleyCoordinate A t) := by
    have he := lastWordFlat_pole_readout hh (lastWordCayleyCoordinate_strictMono A ht)
    dsimp only at he
    rw [← hA, lastWordCayleyFrequency_coordinate] at he
    exact he
  have hu (i : Fin 3) : u i = directFlatParameter h (v i) := hc (hpo i)
  have ha (i : Fin 7) :
      a i = directFlatParameter h (z i) - (directFlatParameter h (z i))⁻¹ := by
    have he := lastWordCayleyFrequency_coordinate 0 (a i)
    change lastWordCayleyFrequency 0 (lastWordFlatPole A (X₀ i)) = a i at he
    rw [hc (hxo i), lastWordCayleyFrequency, zero_add] at he
    exact he.symm
  obtain ⟨hδ, hW, hprod⟩ := F.ordinary_readings N.width_pos
  obtain ⟨hδ₁, hσ, hs, ha₁⟩ := F.actual_early_angles hx hx₀ hp hp₀ hps hap hpd hep
  obtain ⟨hS, hD, hDhi⟩ := zeroConstantPair_flat_bounds hh hh₁ hδ hδ₁ hσ
    (hA ▸ hW) hprod
  have hS₀ : 2 * u 0 < a 0 := by
    rw [hu 0, ha 0]
    exact zeroConstant_early_flat_bound hh (hv 0) (hz 0) hs.1
  have hA₁ : 2 * u 0 < a 1 := by
    rw [hu 0, ha 1]
    exact zeroConstant_early_flat_bound hh (hv 0) (hz 1) ha₁.1
  have hcontact (i : Fin 7) (ε : Bool)
      (he : if ε then (X₀ i - X₀ 0) * (X₀ i - X₀ 1) * (X₀ i - X₀ 6) = 0
        else (X₀ i - X₀ 4) * (X₀ i - X₀ 5) = 0) :
      if ε then P.2.eval (a i) = 0 else P.1.eval (a i) = 0 := by
    let q := directFlatParameter h (z i)
    obtain ⟨hU, hV, hR⟩ := zeroConstantFlat_residual_ratio hh hδ hσ hprod (hz i)
    have hδz := (zeroConstant_residual_products_pos hh hδ hprod (hz i)).2
    have he' := lastWord_factor_ratio_of_den_ne N.amp_pos (lastWordCayleyCoordinate_pos _ _)
      (lastWordCayleyCoordinate_pos _ _) (lastWordCayleyCoordinate_pos _ _)
      (lastWordCayleyCoordinate_pos _ _) hh hδz.ne' F.factor ε
      (by
        change (let w := lastWordCayleyFrequency A (z i)
          if ε then (w - X₀ 0) * (w - X₀ 1) * (w - X₀ 6) = 0
          else (w - X₀ 4) * (w - X₀ 5) = 0)
        simpa only [z, lastWordCayleyFrequency_coordinate] using he)
    have hratio : directCayley (u 0) q * directCayley (u 1) q * directCayley (u 2) q *
        (directResidualU (-S) D 0 q / directResidualV (-S) D 0 q) =
          if ε then 1 else -1 := by
      unfold q
      rw [hu 0, hu 1, hu 2, directCayley_flatParameter hh (hv 0) (hz i),
        directCayley_flatParameter hh (hv 1) (hz i), directCayley_flatParameter hh (hv 2) (hz i)]
      rw [← hR]
      linear_combination he'
    have hupos (j : Fin 3) : 0 < u j := lastWordCayleyCoordinate_pos _ _
    have hzq := directFlatContact_zero (hupos 0) (hupos 1) (hupos 2)
      (directFlatParameter_mem hh (hz i)).1 hU hV ε hratio
    change (if ε then P.2.eval (a i) = 0 else P.1.eval (a i) = 0)
    obtain ⟨hQ, hC⟩ := zeroConstantFlatSpectra_eval (u := u 0) (v := u 1) (w := u 2)
      (S := S) (t := a i) hD
    change P.1.eval (a i) = _ at hQ
    change P.2.eval (a i) = _ at hC
    rw [hC, hQ, ha i]
    exact hzq
  exact ⟨hS, hD, hDhi, hS₀, hA₁, hcontact 0 true (by simp), hcontact 1 true (by simp),
    hcontact 6 true (by simp), hcontact 4 false (by simp), hcontact 5 false (by simp)⟩

end SPR.N7
