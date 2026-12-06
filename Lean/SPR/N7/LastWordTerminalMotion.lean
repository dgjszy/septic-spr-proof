import Mathlib.Tactic

/-!
# Terminal ratios transfer to the same physical moving point

The sharp comparison uses the actual last contact as a cutoff
bound. Every allowed physical cutoff lies beyond that contact,
so both entries of the minimum can only decrease.
-/

namespace SPR.N7

/-- The terminal comparison with the actual last root implies the
moving-point fee for every admissible original physical origin. -/
theorem lastWord_late_motion_of_terminal_ratio {y d z f T L J K : ℝ}
    (hyd : y < d) (hdz : d < z) (hzf : z < f) (hfT : f < T)
    (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hL : K * min ((d - y) / (f - y)) (J * (z - d) / (f - d)) ≤ 1 - L) :
    let χ := J * (z - d) * (T - y) / ((d - y) * (T - d))
    K * min 1 χ ≤ (T - y) * (1 - L) / (d - y) := by
  let χ := J * (z - d) * (T - y) / ((d - y) * (T - d))
  let A := (d - y) / (T - y)
  let C := J * (z - d) / (T - d)
  have hdy := sub_pos.mpr hyd
  have hTy := sub_pos.mpr (hyd.trans (hdz.trans (hzf.trans hfT)))
  have hfdy := sub_pos.mpr (hyd.trans (hdz.trans hzf))
  have hfd := sub_pos.mpr (hdz.trans hzf)
  have hTd := sub_pos.mpr (hdz.trans (hzf.trans hfT))
  have hA : 0 < A := div_pos hdy hTy
  have hA' : A ≤ (d - y) / (f - y) :=
    div_le_div_of_nonneg_left hdy.le hfdy (sub_le_sub_right hfT.le y)
  have hC : C ≤ J * (z - d) / (f - d) :=
    div_le_div_of_nonneg_left (mul_nonneg hJ (sub_pos.mpr hdz).le) hfd (sub_le_sub_right hfT.le d)
  have he : A * χ = C := by
    unfold A χ C
    field_simp [hdy.ne', hTy.ne', hTd.ne']
  have hmin : A * min 1 χ = min A C := by
    rw [mul_min_of_nonneg _ _ hA.le, mul_one, he]
  have h := (mul_le_mul_of_nonneg_left (min_le_min hA' hC) hK).trans hL
  have hout : A * (K * min 1 χ) ≤ 1 - L := by
    rw [← mul_assoc, mul_comm A K, mul_assoc, hmin]
    exact h
  have ht : K * min 1 χ ≤ (1 - L) / A := by
    apply (le_div_iff₀ hA).mpr
    rw [mul_comm]
    exact hout
  change K * min 1 χ ≤ _
  calc
    _ ≤ (1 - L) / A := ht
    _ = _ := by unfold A; rw [div_div_eq_mul_div]; ring

end SPR.N7
