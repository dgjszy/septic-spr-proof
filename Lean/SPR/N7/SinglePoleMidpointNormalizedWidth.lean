import SPR.N7.SinglePoleMidpointMassCompatibility
import SPR.N7.SinglePoleMidpointTransportMass

/-!
# The normalized endpoint width remains compatible

Normalizing the endpoint polynomial preserves the original
late moment and rescales both early readings together.
The positive cubic coordinate controls the total width.
-/

namespace SPR.N7

open Finset

/-- At fixed midpoint geometry, transport to a normalized width
supported on the zeroth and third ordinary powers. -/
theorem MidpointMotionContext.transport_width (P : MidpointMotionContext)
    {z l m : ℝ} {w : Fin 4 → ℝ}
    (hl : 1 / 2 < l) (hlm : l < m) (hm : m < 1)
    (hg : ∀ t, singlePoleContactFamily P.τ P.v z t = (t - l) * (t - m))
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (hc : P.compatibility z w = 0) (h₃ : 0 < w 3) :
    ∃ (W : Fin 4 → ℝ) (s : ℝ), 0 < s ∧ W ∈ stdSimplex ℝ (Fin 4) ∧
      W 1 = 0 ∧ W 2 = 0 ∧ w 3 ≤ s * W 3 ∧ P.compatibility z W = 0 ∧
      s * (∑ j, W j * midpointWidthDen (1 - l) (1 - m) j) =
        ∑ j, w j * midpointWidthDen (1 - l) (1 - m) j ∧
      s * (∑ j, W j * midpointWidthLateNum (1 - l) (1 - m) j) =
        ∑ j, w j * midpointWidthLateNum (1 - l) (1 - m) j ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∑ j, w j * midpointWidthEarlyNum (1 - l) (1 - m) r j) ≤
            s * (∑ j, W j * midpointWidthEarlyNum (1 - l) (1 - m) r j) := by
  let L := 1 - l
  let M := 1 - m
  let W₀ := midpointEndpointWidth L M w
  let s := ∑ j, W₀ j
  let W (j : Fin 4) := W₀ j / s
  have hl₀ : 0 < l := (show (0 : ℝ) < 1 / 2 by norm_num).trans hl
  have hL : 0 < L := sub_pos.mpr (hlm.trans hm)
  have hM : 0 < M := sub_pos.mpr hm
  have hL₂ : L < 1 / 2 := by unfold L; linarith only [hl]
  have hM₂ : M < 1 / 2 := by unfold M; linarith only [hl, hlm]
  obtain ⟨hW, hW₁, hW₂, hW₃, htot, hmom, hchord⟩ :=
    midpointEndpointWidth_transport hL hM hL₂ hM₂ hw.1
  have hs : 0 < s := sum_pos' (fun j _ ↦ hW j)
    ⟨3, mem_univ _, h₃.trans_le hW₃⟩
  have hscale (p : Fin 4 → ℝ) : s * (∑ j, W j * p j) = ∑ j, W₀ j * p j := by
    unfold W
    rw [midpointWidth_sum_div, mul_div_cancel₀ _ hs.ne']
  have hnorm : W ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun j ↦ div_nonneg (hW j) hs.le, ?_⟩
    change ∑ j, W₀ j / s = 1
    rw [← sum_div]
    exact div_self hs.ne'
  have hc₀ := (P.compatibility_iff_mass hl₀ hlm hm hg hw).mp hc
  have hc₁ : P.compatibility z W = 0 := by
    apply (P.compatibility_iff_mass hl₀ hlm hm hg hnorm).mpr
    change (1 - P.v) * (∑ j, W j * midpointWidthDen L M j) =
      ∑ j, W j * midpointWidthLateNum L M j
    apply mul_left_cancel₀ hs.ne'
    rw [mul_left_comm s, hscale, hscale, htot, hmom]
    exact hc₀
  refine ⟨W, s, hs, hnorm, ?_, ?_, ?_, hc₁, ?_, ?_, ?_⟩
  · change W₀ 1 / s = 0
    change W₀ 1 = 0 at hW₁
    rw [hW₁, zero_div]
  · change W₀ 2 / s = 0
    change W₀ 2 = 0 at hW₂
    rw [hW₂, zero_div]
  · change w 3 ≤ s * (W₀ 3 / s)
    rwa [mul_div_cancel₀ _ hs.ne']
  · rw [hscale]
    exact htot
  · rw [hscale]
    exact hmom
  · intro r hr hr₁
    rw [hscale]
    exact hchord r hr hr₁

end SPR.N7
