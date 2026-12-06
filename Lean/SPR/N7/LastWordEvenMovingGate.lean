import SPR.N7.LastWordEvenWidthJets
import SPR.N7.LastWordLateMovingPoint

/-!
# The lower even corner moves past the test point in the same box

The original late width divided differences and the five even sign
readings together imply the strict position comparison. All widths
in this step are the same ordinary even width polynomial.
-/

namespace SPR.N7

open Polynomial

/-- The actual scaled second difference at the repeated late point.
The scale is strictly positive and cancels from the moving-point test. -/
theorem lastWordEven_width_moving_compare {s a t d e z f γ j C : ℝ} {W : ℝ[X]}
    (hsa : s < a) (hat : a < t) (htd : t < d) (hde : d < e) (hdz : d < z) (hzf : z < f)
    (hef : e < f) (hγ : 0 < γ) (hWd : W.natDegree ≤ 3)
    (hWs : 0 < W.eval s) (hWa : W.eval s ≤ W.eval a) (hWf : 0 < W.eval f)
    (hSec : lastWordEvenRatio W s a f e - lastWordEvenRatio W s a f d = (e - d) * (γ * j))
    (hSlope : lastWordEvenRatioSlope W (lastWordEvenUpperCubic s a f) d =
      γ * j + (d - e) * (γ * C))
    (hGate : j ≤ (d - t) * ((z - d) / (z - t) * C)) :
    lastWordEvenRatio W s a f e < lastWordEvenRatio W s a f t := by
  let R := lastWordEvenRatio W s a f
  let B := W.eval s / ((a - s) * (f - s))
  let A := W.eval a / ((a - s) * (f - a))
  let F := W.eval f / ((f - s) * (f - a))
  let G := lastWordEvenWidthDifference s a f A B F d e
  let A' := A / ((d - a) * (e - a))
  let B' := B / ((d - s) * (e - s))
  let F' := F / ((f - d) * (f - e))
  let G' (v : ℝ) := A' / (v - a) - B' / (v - s) + F' / (f - v)
  have had := hat.trans htd
  have hae := had.trans hde
  obtain ⟨hB, hBA, hF, κ, hR⟩ := lastWordEven_width_residues hsa
    (hae.trans hef) hWd hWs hWa hWf
  have hB' : 0 < B' := div_pos hB (mul_pos (sub_pos.mpr (hsa.trans had))
    (sub_pos.mpr (hsa.trans hae)))
  have hBA' : B' < A' := by
    have hA := hB.trans hBA
    have hb := mul_pos (sub_pos.mpr (hsa.trans had)) (sub_pos.mpr (hsa.trans hae))
    have ha := mul_pos (sub_pos.mpr had) (sub_pos.mpr hae)
    exact (div_lt_div_of_pos_right hBA hb).trans_le
      (div_le_div_of_nonneg_left hA.le ha
        (mul_le_mul (sub_le_sub_left hsa.le d) (sub_le_sub_left hsa.le e)
          (sub_pos.mpr hae).le (sub_pos.mpr (hsa.trans had)).le))
  have hF' : 0 ≤ F' := div_nonneg hF.le (mul_pos (sub_pos.mpr (hde.trans hef)) (sub_pos.mpr hef)).le
  have hGG (v : ℝ) : G v = G' v := by
    unfold G G' A' B' F' lastWordEvenWidthDifference
    simp only [div_div, mul_comm, mul_left_comm, mul_assoc]
  have hm : (R e - R d) / (e - d) = γ * j := by
    exact (div_eq_iff (sub_pos.mpr hde).ne').mpr (by simpa [mul_comm] using hSec)
  obtain ⟨hDiff, hJet⟩ := lastWordEven_width_residue_differences hsa had hde hef hR
  change (e - d) * G d = (R e - R d) / (e - d) -
    lastWordEvenRatioSlope W (lastWordEvenUpperCubic s a f) d at hJet
  rw [hm, hSlope] at hJet
  have hGd : G d = γ * C := by
    apply (mul_right_inj' (sub_pos.mpr hde).ne').mp
    linear_combination hJet
  obtain ⟨_, hG⟩ := lastWord_late_residue_lower hsa hat htd hdz hzf hB' hBA' hF'
  change (z - d) / (z - t) * G' d < G' t at hG
  rw [← hGG d, ← hGG t, hGd] at hG
  have hp := mul_lt_mul_of_pos_left hG (sub_pos.mpr htd)
  have hq := mul_le_mul_of_nonneg_left hGate hγ.le
  have hpos : 0 < (d - t) * G t - γ * j := by
    linarith only [hp, hq, show (d - t) * ((z - d) / (z - t) * (γ * C)) =
      γ * ((d - t) * ((z - d) / (z - t) * C)) by ring]
  have he : R t - R e = (e - t) * ((d - t) * G t - (R e - R d) / (e - d)) :=
    hDiff t ⟨hat, htd⟩
  rw [hm] at he
  apply sub_pos.mp
  change 0 < R t - R e
  rw [he]
  exact mul_pos (sub_pos.mpr (htd.trans hde)) hpos

/-- If the five even sign readings hold whenever the trial point is
at or beyond the physical middle root, the moving gate puts it below
that root. -/
theorem lastWordEven_middle_after_trial {s a t c d e f : ℝ} {W Fplus Fminus : ℝ[X]}
    (hsa : s < a) (hat : a < t) (htd : t < d) (hde : d < e) (hef : e < f)
    (hdeg : Fplus.natDegree ≤ 3) (hW : W = Fplus - Fminus)
    (hs : 0 < Fplus.eval s) (ha : Fplus.eval a ≤ 0)
    (ht : c ≤ t → 0 ≤ Fminus.eval t) (he : Fminus.eval e < 0) (hf : 0 < Fplus.eval f)
    (hmove : lastWordEvenRatio W s a f e < lastWordEvenRatio W s a f t) : t < c := by
  by_contra! hct
  have h := lastWord_even_ratio_lt hsa hat (htd.trans hde) hef hdeg hW hs ha (ht hct) he hf
  exact hmove.not_gt h

end SPR.N7
