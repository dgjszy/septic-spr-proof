import SPR.N7.ProperZeroPoles
import SPR.N7.ProperZeroSaturation
import SPR.N7.ProperZeroQuadrature

/-!
# From two saturated spectra to the signed pencil comparison

Two actual corner spectra sharing an even end agree at the even
reference poles. Their double-root decompositions recover the common
value through a signed geometric mean. Both signs of that value's
factorization enter the same five-node comparison.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- The negative odd axis of the normalized reference has coefficient
minus one in degree two. -/
theorem ProperZeroReference.negOdd_degree_coeff {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) :
    (-oddAxis c).natDegree ≤ 2 ∧ (-oddAxis c).coeff 2 = -1 := by
  constructor
  · rw [natDegree_neg]
    exact oddAxis_degree_le h.degree.le
  · have hd : (oddAxis c).natDegree = 2 := by
      rw [oddAxis_degree h.monic h.hurwitz (by rw [h.degree]; decide), h.degree]
    rw [coeff_neg, ← hd, coeff_natDegree, h.odd_factor,
      (nodeProduct_monic h.poles.odd).leadingCoeff]

/-- The two spectra agree at the reference poles and give the value of the two
pencils there. This formulation also applies to the reciprocal spectra. -/
structure SaturatedPencilData (e f : ℝ) (D W P R : ℝ[X]) (H : ℝ) : Prop where
  other_degree : D.natDegree ≤ 2
  other_coeff : D.coeff 2 = -1
  scale_pos : 0 < H
  first_ne : P ≠ 0
  first_degree : P.natDegree ≤ 5
  first_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ P.eval x
  second_ne : R ≠ 0
  second_degree : R.natDegree ≤ 5
  second_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x
  agrees : ∀ z ∈ ({e, f} : Set ℝ), P.eval z = R.eval z
  pole_identity : ∀ z ∈ ({e, f} : Set ℝ), D.eval z * W.eval z * H = -R.eval z

/-- A comparison for two saturated spectra with their common pole data. -/
theorem SaturatedPencilData.ratio_comparison {e f H : ℝ} {D W P R : ℝ[X]}
    (h : SaturatedPencilData e f D W P R H)
    {u₁ u₂ v₁ v₂ p q u v σ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hu₁₂ : u₁ ≠ u₂) (hv₁₂ : v₁ ≠ v₂)
    (hB₁ : P.eval u₁ = 0)
    (hB₂ : P.eval u₂ = 0)
    (hQ₁ : R.eval v₁ = 0)
    (hQ₂ : R.eval v₂ = 0)
    {ts : Fin 5 → ℝ} (hts : StrictMono ts) (hts₀ : ∀ i, 0 < ts i)
    (he : ts 1 = e) (hf : ts 3 = f)
    (hW : W = (X - C (ts 0)) * (X - C (ts 2)) * (X - C (ts 4)))
    (hp : 0 ≤ p) (hq' : 0 ≤ q)
    (hF₀ : 0 < (ts 0 - p) * (ts 0 - q)) (hF₂ : 0 < (ts 2 - p) * (ts 2 - q))
    (hF₄ : 0 < (ts 4 - p) * (ts 4 - q))
    (huv : u < v) (hu₀ : u ≠ ts 1) (hv₀ : v ≠ ts 1) (hu₃ : u ≠ ts 3) (hv₃ : v ≠ ts 3)
    (hprod : ∀ z : ℝ, ((z - u₁) * (z - u₂)) * ((z - v₁) * (z - v₂)) =
      (z - p) * (z - q) * (z - u) * (z - v))
    (hsign : ∀ z ∈ ({ts 1, ts 3} : Set ℝ),
      0 ≤ σ * (((z - u₁) * (z - u₂)) * ((z - v₁) * (z - v₂))))
    (hσ : σ ^ 2 = 1) :
    0 < σ * (D.eval u / (polePencil (ts 1) (ts 3)).eval u -
      D.eval v / (polePencil (ts 1) (ts 3)).eval v) := by
  have hsne : σ ≠ 0 := by intro hz; simp [hz] at hσ
  obtain ⟨α, β, hα, hβ, hαβ, hP⟩ := exists_affine_residual_of_two_contacts
    h.first_ne h.first_degree h.first_nonneg hu₁ hu₂ hu₁₂ hB₁ hB₂
  obtain ⟨γ, δ, hγ, hδ, hγδ, hR⟩ := exists_affine_residual_of_two_contacts
    h.second_ne h.second_degree h.second_nonneg hv₁ hv₂ hv₁₂ hQ₁ hQ₂
  let g (z : ℝ) := (z - p) * (z - q) * Real.sqrt ((α * z + β) * (γ * z + δ))
  have hroot (z : ℝ) (hz : z ∈ ({ts 1, ts 3} : Set ℝ)) :
      D.eval z * W.eval z * H = -σ * g z * (z - u) * (z - v) := by
    have hzpos : 0 < z := by
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact hts₀ 1
      · rw [Set.mem_singleton_iff.mp hz]
        exact hts₀ 3
    have hPR := h.agrees z (by simpa only [he, hf] using hz)
    have hsqrt : Real.sqrt ((α * z + β) * (γ * z + δ)) ^ 2 =
        (α * z + β) * (γ * z + δ) := Real.sq_sqrt (by positivity)
    have hRz : R.eval z = σ * Real.sqrt ((α * z + β) * (γ * z + δ)) *
        (((z - u₁) * (z - u₂)) * ((z - v₁) * (z - v₂))) := by
      apply (sq_eq_sq₀ (h.second_nonneg z hzpos.le) (by
        calc
          _ = Real.sqrt ((α * z + β) * (γ * z + δ)) *
              (σ * (((z - u₁) * (z - u₂)) * ((z - v₁) * (z - v₂)))) := by ring
          _ ≥ 0 := mul_nonneg (Real.sqrt_nonneg _) (hsign z hz))).mp
      calc
        _ = P.eval z * R.eval z := by rw [hPR, pow_two]
        _ = _ := by
          rw [hP, hR]
          simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_sub, mul_pow, hsqrt, hσ]
          ring
    have hrel := h.pole_identity z (by simpa only [he, hf] using hz)
    rw [hrel, hRz, hprod]
    dsimp only [g]
    ring
  apply signed_saturated_ratio_comparison hts hts₀ hα hβ hγ hδ hαβ hγδ
    hp hq' hF₀ hF₂ hF₄ h.other_degree h.other_coeff h.scale_pos hsne huv hu₀ hv₀ hu₃ hv₃
  dsimp only
  intro z hz
  rw [← hW]
  exact hroot z hz

/-- Saturated spectra on the same physical even end yield a strict
signed ratio comparison at the two omitted contact roots. -/
theorem ProperZeroReference.saturated_even_ratio_comparison {K : Box 7} {c A B Q : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains A) (hb : K.Contains B) (hq : K.Contains Q)
    (hBA : evenAxis B = evenAxis A) (hQA : evenAxis Q = evenAxis A)
    {u₁ u₂ v₁ v₂ p q u v σ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hu₁₂ : u₁ ≠ u₂) (hv₁₂ : v₁ ≠ v₂)
    (hB₁ : (properZeroSpectrum c B).eval u₁ = 0)
    (hB₂ : (properZeroSpectrum c B).eval u₂ = 0)
    (hQ₁ : (properZeroSpectrum c Q).eval v₁ = 0)
    (hQ₂ : (properZeroSpectrum c Q).eval v₂ = 0)
    {ts : Fin 5 → ℝ} (hts : StrictMono ts) (hts₀ : ∀ i, 0 < ts i)
    (he : ts 1 = h.poles.even 0) (hf : ts 3 = h.poles.even 1)
    (hW : evenPencil A = (X - C (ts 0)) * (X - C (ts 2)) * (X - C (ts 4)))
    (hp : 0 ≤ p) (hq' : 0 ≤ q)
    (hF₀ : 0 < (ts 0 - p) * (ts 0 - q)) (hF₂ : 0 < (ts 2 - p) * (ts 2 - q))
    (hF₄ : 0 < (ts 4 - p) * (ts 4 - q))
    (huv : u < v) (hu₀ : u ≠ ts 1) (hv₀ : v ≠ ts 1) (hu₃ : u ≠ ts 3) (hv₃ : v ≠ ts 3)
    (hprod : ∀ z : ℝ, ((z - u₁) * (z - u₂)) * ((z - v₁) * (z - v₂)) =
      (z - p) * (z - q) * (z - u) * (z - v))
    (hsign : ∀ z ∈ ({ts 1, ts 3} : Set ℝ),
      0 ≤ σ * (((z - u₁) * (z - u₂)) * ((z - v₁) * (z - v₂))))
    (hσ : σ ^ 2 = 1) :
    0 < σ * ((-oddAxis c).eval u / (polePencil (ts 1) (ts 3)).eval u -
      (-oddAxis c).eval v / (polePencil (ts 1) (ts 3)).eval v) := by
  let D := -oddAxis c
  let W := evenPencil A
  let H := A.coeff 6
  let P := properZeroSpectrum c B
  let R := properZeroSpectrum c Q
  have hzF (z : ℝ) (hz : z ∈ ({h.poles.even 0, h.poles.even 1} : Set ℝ)) :
      (evenAxis c).eval z = 0 := by
    rw [h.even_factor, eval_C_mul, eval_nodeProduct, Fin.prod_univ_two]
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · simp
    · rw [Set.mem_singleton_iff.mp hz, sub_self, mul_zero, mul_zero]
  obtain ⟨hD, hD₂⟩ := h.negOdd_degree_coeff
  have hdata : SaturatedPencilData (h.poles.even 0) (h.poles.even 1) D W P R H := by
    refine ⟨hD, hD₂, h.denominator_six_pos ha,
      h.spectrum_ne_zero hb, properZeroSpectrum_degree_le h.degree.le hb.2.1.le,
      fun _ hx ↦ h.spectrum_nonneg hb hx,
      h.spectrum_ne_zero hq, properZeroSpectrum_degree_le h.degree.le hq.2.1.le,
      fun _ hx ↦ h.spectrum_nonneg hq hx, ?_, ?_⟩
    · intro z hz
      simp only [P, R, properZeroSpectrum, eval_sub, eval_mul, hzF z hz, zero_mul, zero_sub,
        hBA, hQA]
    · intro z hz
      simp only [D, W, evenPencil, H, R, properZeroSpectrum, eval_neg, eval_mul, eval_sub,
        eval_C, hzF z hz, zero_mul, zero_sub, hQA]
      field_simp [(h.denominator_six_pos ha).ne']
  exact hdata.ratio_comparison hu₁ hu₂ hv₁ hv₂ hu₁₂ hv₁₂ hB₁ hB₂ hQ₁ hQ₂
    hts hts₀ he hf hW hp hq' hF₀ hF₂ hF₄ huv hu₀ hv₀ hu₃ hv₃ hprod hsign hσ

end

end SPR.N7
