import SPR.N7.DirectLastMediumWindow

/-!
# The middle window is strictly positive on the common normalized scale

The true first reference pole is below one in the original sheet.
The resulting flat middle-pole inequalities force the scale
parameter used by the certified late comparison below one.
-/

namespace SPR.N7

/-- The first ordinary pole bound and the middle-window gate give
the strictly positive normalized parameter range used by the long fee. -/
theorem directLast_normalized_middle_bound {h U V : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hU : 0 < U)
    (hU₁ : U < (1 - h) / (1 + h)) (hV : 4 / 3 < V) (hSum : 16 / 9 < h + V) :
    1 + U * V < V ^ 2 := by
  have hV₀ : 0 < V := (by norm_num : (0 : ℝ) < 4 / 3).trans hV
  have hU' : U < 1 := hU₁.trans ((div_lt_one (by positivity)).mpr (by linarith only [hh]))
  by_cases hlarge : (5 / 3 : ℝ) ≤ V
  · have hlarge₂ : 0 ≤ V - 5 / 3 := sub_nonneg.mpr hlarge
    have h := mul_nonneg hlarge₂ (show 0 ≤ V + 2 / 3 by positivity)
    have hu := mul_lt_mul_of_pos_right hU' hV₀
    nlinarith only [h, hu]
  have hV₁ : V < 5 / 3 := lt_of_not_ge hlarge
  let d := (16 / 9 : ℝ) - V
  have hd : 0 < d := by unfold d; linarith only [hV₁]
  have hhd : d < h := by unfold d; linarith only [hSum]
  have hcompare : (1 - h) / (1 + h) < (1 - d) / (1 + d) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hhd]
  have hD : 0 < 25 - 9 * V := by linarith only [hV₁]
  have hcap : U < (9 * V - 7) / (25 - 9 * V) := by
    refine hU₁.trans (hcompare.trans_eq ?_)
    apply (div_eq_div_iff (show 1 + d ≠ 0 by positivity) hD.ne').mpr
    unfold d
    ring
  let t := 3 * V - 4
  have ht : 0 ≤ t := by unfold t; linarith only [hV]
  have ht₁ : t ≤ 1 := by unfold t; linarith only [hV₁]
  have ht₂ : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have ht₃ : t ^ 3 ≤ t := by
    have hp := mul_le_mul_of_nonneg_left ht₂ ht
    nlinarith only [hp, ht₂]
  have hp : 0 < -9 * V ^ 3 + 16 * V ^ 2 + 16 * V - 25 := by
    have he : 9 * (-9 * V ^ 3 + 16 * V ^ 2 + 16 * V - 25) = 31 + 32 * t - 20 * t ^ 2 - 3 * t ^ 3 :=
      by unfold t; ring
    linarith only [he, ht, ht₂, ht₃]
  have hUcap := (lt_div_iff₀ hD).mp hcap
  have hprod := mul_lt_mul_of_pos_right hUcap hV₀
  have hFee : (1 + U * V) * (25 - 9 * V) < V ^ 2 * (25 - 9 * V) := by
    linarith only [hprod, hp]
  exact lt_of_mul_lt_mul_right hFee hD.le

end SPR.N7
