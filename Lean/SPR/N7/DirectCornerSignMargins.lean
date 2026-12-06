import SPR.N7.SepticAxisGeometry

/-!
# The strict even-axis margins at the actual odd roots

For a stable septic corner, the full even factorization
alternates signs at the three genuine odd roots. The statement
preserves the corner's own positive leading scale.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- At the three actual odd roots the stable corner's even
axis has respectively negative, positive and negative values. -/
theorem septic_even_signs_at_odd_roots {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) :
    let R := axisRoots (by decide) hm hd hs
    (evenAxis a).eval (R.odd 0) < 0 ∧ 0 < (evenAxis a).eval (R.odd 1) ∧
      (evenAxis a).eval (R.odd 2) < 0 := by
  let R := axisRoots (by decide) hm hd hs
  obtain ⟨h₆, he⟩ := septic_even_axis_eval_scaled hm hd hs
  change (evenAxis a).eval (R.odd 0) < 0 ∧ 0 < (evenAxis a).eval (R.odd 1) ∧
    (evenAxis a).eval (R.odd 2) < 0
  rw [he, he, he]
  refine ⟨?_, ?_, ?_⟩
  · have h₀ := sub_neg.mpr (R.even_before_odd 0 0 le_rfl)
    have h₁ := sub_pos.mpr (R.odd_before_even 0 1 (by decide))
    have h₂ := sub_pos.mpr (R.odd_before_even 0 2 (by decide))
    exact mul_neg_of_pos_of_neg h₆ (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h₀ h₁) h₂)
  · have h₀ := sub_neg.mpr (R.even_before_odd 0 1 (by decide))
    have h₁ := sub_neg.mpr (R.even_before_odd 1 1 le_rfl)
    have h₂ := sub_pos.mpr (R.odd_before_even 1 2 (by decide))
    exact mul_pos h₆ (mul_pos (mul_pos_of_neg_of_neg h₀ h₁) h₂)
  · have h₀ := sub_neg.mpr (R.even_before_odd 0 2 (by decide))
    have h₁ := sub_neg.mpr (R.even_before_odd 1 2 (by decide))
    have h₂ := sub_neg.mpr (R.even_before_odd 2 2 le_rfl)
    exact mul_neg_of_pos_of_neg h₆ (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₀ h₁) h₂)

/-- At the three actual even roots the stable corner's odd
axis has respectively positive, negative and positive values. -/
theorem septic_odd_signs_at_even_roots {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) :
    let R := axisRoots (by decide) hm hd hs
    0 < (oddAxis a).eval (R.even 0) ∧ (oddAxis a).eval (R.even 1) < 0 ∧
      0 < (oddAxis a).eval (R.even 2) := by
  let R := axisRoots (by decide) hm hd hs
  change 0 < (oddAxis a).eval (R.even 0) ∧ (oddAxis a).eval (R.even 1) < 0 ∧
    0 < (oddAxis a).eval (R.even 2)
  rw [septic_odd_axis_eval hm hd hs, septic_odd_axis_eval hm hd hs, septic_odd_axis_eval hm hd hs]
  refine ⟨?_, ?_, ?_⟩
  · exact mul_pos (mul_pos (sub_pos.mpr (R.even_before_odd 0 0 le_rfl))
      (sub_pos.mpr (R.even_before_odd 0 1 (by decide))))
      (sub_pos.mpr (R.even_before_odd 0 2 (by decide)))
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (R.odd_before_even 0 1 (by decide))) (sub_pos.mpr (R.even_before_odd 1 1 le_rfl)))
      (sub_pos.mpr (R.even_before_odd 1 2 (by decide)))
  · exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (R.odd_before_even 0 2 (by decide)))
      (sub_neg.mpr (R.odd_before_even 1 2 (by decide))))
      (sub_pos.mpr (R.even_before_odd 2 2 le_rfl))

end SPR.N7
