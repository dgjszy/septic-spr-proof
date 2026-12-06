import SPR.N7.SourcePhaseBands

/-!
# Septic axis factorizations and open phase cells

The six interlacing roots of a monic Hurwitz septic can be located on
either side of a sample from its open phase cell. The odd axis has
leading coefficient minus one and factors into the three odd roots.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

local notation "quarter" => (Real.pi / 2)

/-- An open phase cell places its sample on the appropriate side of a root
at a specified positive quarter-turn crossing. -/
theorem phase_root_cell_order {a : ℝ[X]} (hs : IsHurwitz a)
    (hd : 0 < a.natDegree) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) {m r : ℕ}
    (hroot : rootPhase a (Real.sqrt x) = (m : ℝ) * quarter)
    (hcell : InPhaseCell r (rootPhase a w)) :
    (m ≤ r → x < w ^ 2) ∧ (r < m → w ^ 2 < x) := by
  have hm := rootPhase_strictMono hs hd
  have hq := Real.pi_div_two_pos.le
  constructor
  · intro h
    have hphase : rootPhase a (Real.sqrt x) < rootPhase a w := by
      rw [hroot]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hq).trans_lt hcell.1
    have hfreq := hm.lt_iff_lt.mp hphase
    rw [← Real.sqrt_sq hw.le] at hfreq
    exact (Real.sqrt_lt_sqrt_iff hx.le).mp hfreq
  · intro h
    have hphase : rootPhase a w < rootPhase a (Real.sqrt x) := by
      rw [hroot]
      have hcast : (r : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
      exact hcell.2.trans_le (mul_le_mul_of_nonneg_right hcast hq)
    have hfreq := hm.lt_iff_lt.mp hphase
    rw [← Real.sqrt_sq hw.le] at hfreq
    exact (Real.sqrt_lt_sqrt_iff (sq_nonneg w)).mp hfreq

/-- An even root is crossed at the positive phase level `2 * i + 1`. -/
theorem septic_even_root_cell {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) (i : Fin 3) {w : ℝ} (hw : 0 < w) {r : ℕ}
    (hcell : InPhaseCell r (rootPhase a w)) :
    let x := (axisRoots (by decide) hm hd hs).even i
    (2 * i.val + 1 ≤ r → x < w ^ 2) ∧ (r < 2 * i.val + 1 → w ^ 2 < x) :=
  phase_root_cell_order hs (by omega) ((axisRoots (by decide) hm hd hs).even_pos i) hw
    (axisRoots_even_phase (by decide) hm hd hs i) hcell

/-- An odd root is crossed at the positive phase level `2 * i + 2`. -/
theorem septic_odd_root_cell {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) (i : Fin 3) {w : ℝ} (hw : 0 < w) {r : ℕ}
    (hcell : InPhaseCell r (rootPhase a w)) :
    let x := (axisRoots (by decide) hm hd hs).odd i
    (2 * i.val + 2 ≤ r → x < w ^ 2) ∧ (r < 2 * i.val + 2 → w ^ 2 < x) :=
  phase_root_cell_order hs (by omega) ((axisRoots (by decide) hm hd hs).odd_pos i) hw
    (axisRoots_odd_phase (by decide) hm hd hs i) hcell

/-- The evaluated odd axis is the product of its three root-minus-sample factors. -/
theorem septic_odd_axis_eval {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) (t : ℝ) :
    let R := axisRoots (by decide) hm hd hs
    (oddAxis a).eval t = (R.odd 0 - t) * (R.odd 1 - t) * (R.odd 2 - t) := by
  let R := axisRoots (by decide) hm hd hs
  have hd' : (oddAxis a).natDegree = 3 := by
    rw [oddAxis_degree hm hs (by omega), hd]
  have h₇ : a.coeff 7 = 1 := by rw [← hd, coeff_natDegree, hm.leadingCoeff]
  have hl : (oddAxis a).leadingCoeff = -1 := by
    rw [leadingCoeff, hd', coeff_oddAxis]
    norm_num [h₇]
  change (oddAxis a).eval t = _
  have hfac : oddAxis a = C (oddAxis a).leadingCoeff * ∏ j : Fin 3, (X - C (R.odd j)) :=
    R.odd_factor
  rw [hfac, hl]
  change (C (-1) * ∏ j : Fin 3, (X - C (R.odd j))).eval t =
    (R.odd 0 - t) * (R.odd 1 - t) * (R.odd 2 - t)
  simp only [Fin.prod_univ_three, eval_mul, eval_sub, eval_X, eval_C]
  ring

/-- Each enumerated even axis root is an actual zero of the even polynomial. -/
theorem septic_even_axis_root {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) (i : Fin 3) :
    let R := axisRoots (by decide) hm hd hs
    (evenAxis a).eval (R.even i) = 0 := by
  let R := axisRoots (by decide) hm hd hs
  change (evenAxis a).eval (R.even i) = 0
  rw [R.even_factor, eval_mul, eval_C, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
  · exact mul_zero _
  · simp

/-- The even axis of a monic Hurwitz septic is a positive multiple of
the product of its three root-minus-sample factors. -/
theorem septic_even_axis_eval_scaled {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 7)
    (hs : IsHurwitz a) :
    let R := axisRoots (by decide) hm hd hs
    0 < a.coeff 6 ∧ ∀ t : ℝ, (evenAxis a).eval t =
      a.coeff 6 * ((R.even 0 - t) * (R.even 1 - t) * (R.even 2 - t)) := by
  let R := axisRoots (by decide) hm hd hs
  have hdeg : (evenAxis a).natDegree = 3 := by rw [evenAxis_degree hm hs, hd]
  have hlc : (evenAxis a).leadingCoeff = -a.coeff 6 := by
    rw [leadingCoeff, hdeg, coeff_evenAxis]
    norm_num
  refine ⟨Hurwitz.hurwitz_coeff_pos hs (by rw [hm.leadingCoeff]; exact zero_lt_one) 6 (by omega), ?_⟩
  intro t
  change (evenAxis a).eval t = _
  rw [R.even_factor, hlc]
  change (C (-a.coeff 6) * ∏ j : Fin 3, (X - C (R.even j))).eval t = _
  simp only [Fin.prod_univ_three, eval_mul, eval_sub, eval_X, eval_C]
  ring

end

end SPR.N7
