import SPR.N7.LastWordLateCrossCharge

/-!
# The late source comparison can move the test point within its window

A positive late slope determines one test point. Passing the source
comparison there places the actual upper contact strictly to its
right, and the original distance multiplier pays the requested fee.
-/

namespace SPR.N7

/-- The positive and negative early residues give positive decreasing
sum throughout the actual late interval. -/
theorem lastWord_late_early_residue_pair {s a t d A B : ℝ}
    (hsa : s < a) (hat : a < t) (htd : t < d)
    (hB : 0 < B) (hBA : B < A) :
    0 < A / (d - a) - B / (d - s) ∧
      A / (d - a) - B / (d - s) < A / (t - a) - B / (t - s) := by
  have htd₀ := hat.trans htd
  have hwd := sub_pos.mpr htd₀
  have hsd := sub_pos.mpr (hsa.trans htd₀)
  have hwt := sub_pos.mpr hat
  have hst := sub_pos.mpr (hsa.trans hat)
  have hA := hB.trans hBA
  have hd : B / (d - s) < A / (d - a) :=
    (div_lt_div_of_pos_right hBA hsd).trans_le
      (div_le_div_of_nonneg_left hA.le hwd (sub_le_sub_left hsa.le d))
  refine ⟨sub_pos.mpr hd, ?_⟩
  have hpos : 0 < A / ((t - a) * (d - a)) - B / ((t - s) * (d - s)) := by
    apply sub_pos.mpr
    exact (div_lt_div_of_pos_right hBA (mul_pos hst hsd)).trans_le
      (div_le_div_of_nonneg_left hA.le (mul_pos hwt hwd)
        (mul_le_mul (sub_le_sub_left hsa.le t) (sub_le_sub_left hsa.le d) hwd.le hst.le))
  have he :
      A / (t - a) - B / (t - s) - (A / (d - a) - B / (d - s)) =
        (d - t) * (A / ((t - a) * (d - a)) - B / ((t - s) * (d - s))) := by
    field_simp [hwt.ne', hwd.ne', hst.ne', hsd.ne']
    ring
  apply sub_pos.mp
  rw [he]
  exact mul_pos (sub_pos.mpr htd) hpos

/-- The latest residue alone may shrink by the exact source cutoff
factor. The two early residues give a strictly larger full comparison. -/
theorem lastWord_late_residue_lower {s a t d z f A B F : ℝ}
    (hsa : s < a) (hat : a < t) (htd : t < d) (hdz : d < z) (hzf : z < f)
    (hB : 0 < B) (hBA : B < A) (hF : 0 ≤ F) :
    let G (v : ℝ) := A / (v - a) - B / (v - s) + F / (f - v)
    0 < G d ∧ (z - d) / (z - t) * G d < G t := by
  let G (v : ℝ) := A / (v - a) - B / (v - s) + F / (f - v)
  let L (v : ℝ) := A / (v - a) - B / (v - s)
  let W := (f - d) / (f - t)
  have hd := hdz.trans hzf
  have ht := htd.trans hd
  obtain ⟨hLd, hLt⟩ := lastWord_late_early_residue_pair hsa hat htd hB hBA
  have hGd : 0 < G d := add_pos_of_pos_of_nonneg hLd (div_nonneg hF (sub_pos.mpr hd).le)
  have hW : W ≤ 1 := (div_le_one (sub_pos.mpr ht)).mpr (sub_le_sub_left htd.le f)
  have hWl : W * L d < L t := by
    have h := mul_le_mul_of_nonneg_right hW hLd.le
    rw [one_mul] at h
    exact h.trans_lt hLt
  have he : W * (F / (f - d)) = F / (f - t) := by
    unfold W
    field_simp [(sub_pos.mpr hd).ne', (sub_pos.mpr ht).ne']
  have hg : W * G d < G t := by
    change W * (L d + F / (f - d)) < L t + F / (f - t)
    rw [mul_add, he]
    linarith only [hWl]
  have hz : (z - d) / (z - t) ≤ W := by
    apply (div_le_div_iff₀ (sub_pos.mpr (htd.trans hdz)) (sub_pos.mpr ht)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzf.le) (sub_nonneg.mpr htd.le)]
  exact ⟨hGd, (mul_le_mul_of_nonneg_right hz hGd.le).trans_lt hg⟩

/-- A valid moving-point comparison gives the strict late multiplier
when the unmultiplied slope would give too small a fee. -/
theorem lastWord_late_moving_charge {y c d J K χ : ℝ}
    (hyc : y < c) (hcd : c < d) (hJ : 0 < J) (hK : 0 < K)
    (hgate : K * min 1 χ ≤ J)
    (hmove : ∀ t ∈ Set.Ioo y d, (d - y) * χ ≤ d - t → t < c) :
    K < (d - y) / (d - c) * J := by
  have hdy := sub_pos.mpr (hyc.trans hcd)
  have hdc := sub_pos.mpr hcd
  have hA : 1 < (d - y) / (d - c) := (one_lt_div hdc).mpr (sub_lt_sub_left hyc d)
  by_cases hJK : K ≤ J
  · refine hJK.trans_lt ?_
    simpa only [one_mul] using mul_lt_mul_of_pos_right hA hJ
  have hJK' : J < K := lt_of_not_ge hJK
  have hχ : χ < 1 := by
    by_contra! hχ
    rw [min_eq_left hχ, mul_one] at hgate
    exact hJK hgate
  rw [min_eq_right hχ.le] at hgate
  let t := d - (d - y) * (J / K)
  have ht : t ∈ Set.Ioo y d := by
    have h₁ := (div_lt_one hK).mpr hJK'
    have h₂ := div_pos hJ hK
    have hu := mul_lt_mul_of_pos_left h₁ hdy
    have hl := mul_pos hdy h₂
    dsimp only [t]
    constructor <;> linarith only [hu, hl]
  have ht₀ : (d - y) * χ ≤ d - t := by
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hK).mpr (by simpa only [mul_comm] using hgate)) hdy.le
    simpa only [t, sub_sub_cancel] using h
  have hc := hmove t ht ht₀
  have h := mul_lt_mul_of_pos_right (sub_lt_sub_left hc d) hK
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ hdc).mpr
  unfold t at h
  have he : (d - (d - (d - y) * (J / K))) * K = (d - y) * J := by
    rw [sub_sub_cancel, mul_assoc, div_mul_cancel₀ _ hK.ne']
  rw [he] at h
  simpa only [mul_comm K] using h

end SPR.N7
