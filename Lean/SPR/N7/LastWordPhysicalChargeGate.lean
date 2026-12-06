import SPR.N7.LastWordPhysicalChargeReadout
import SPR.N7.LastWordTwoChargeGate
import SPR.N7.ReversedOddWidth

/-!
# The physical moving gate pays the exact upper-contact charges

The late slope is read at the same lower contact. Its strict
comparison with the actual upper contact retains the positive
mixed distance term and applies to the unmodified ordinary width.
-/

namespace SPR.N7

open Polynomial

/-- The strict late charge keeps the full product of the two physical
late distance increments. -/
theorem LastWordPhysicalChargeReadout.late_margin {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {u v α β : ℝ} {V : ℝ[X]} (F : LastWordPhysicalChargeReadout p x u v α β V)
    (h₀ : 0 < p 0) (hx : StrictMono x) (hxs : p 0 < x 0) (hay : x 1 < p 1)
    (hyc : p 1 < x 3) (hez : x 5 < p 2) (hzf : p 2 < x 6) (hα : α < x 0) (hβ : 0 < β)
    {K χ : ℝ} (hK : 0 ≤ K) :
    let y := p 1
    let c := x 3
    let d := x 4
    let e := x 5
    let J := lastWordLateHeightSlope 0 (p 0) (x 0) (x 1) α β y d
    let P := c * (c - α) / lastWordLateDistanceSq α β c
    let j := c * V.derivative.eval c / V.eval c
    0 < J → K * min 1 χ ≤ J →
      (∀ t ∈ Set.Ioo y d, (d - y) * χ ≤ d - t → t < c) →
      K + P - (1 + j) / 2 + c * (c - y) / ((d - c) * (e - c)) < c * F.late := by
  let y := p 1
  let c := x 3
  let d := x 4
  let e := x 5
  let H := lastWordLateHeight 0 (p 0) (x 0) (x 1) α β
  let J := lastWordLateHeightSlope 0 (p 0) (x 0) (x 1) α β y d
  let P := c * (c - α) / lastWordLateDistanceSq α β c
  let j := c * V.derivative.eval c / V.eval c
  change 0 < J → K * min 1 χ ≤ J →
      (∀ t ∈ Set.Ioo y d, (d - y) * χ ≤ d - t → t < c) →
      K + P - (1 + j) / 2 + c * (c - y) / ((d - c) * (e - c)) < c * F.late
  intro hJ hgate hmove
  have hsa := hx (by decide : (0 : Fin 7) < 1)
  have hcd : c < d := hx (by decide)
  have hde : d < e := hx (by decide)
  have hH {t : ℝ} (ht : x 1 < t) : 0 < H t := by
    unfold H lastWordLateHeight
    have hh := hxs.trans (hsa.trans ht)
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr (h₀.trans hh))
      (sub_pos.mpr (hsa.trans ht))) (sub_pos.mpr ht))
      (mul_pos (sub_pos.mpr hh) (by unfold lastWordLateDistanceSq; positivity))
  have hc : 0 < c := h₀.trans (hxs.trans (hsa.trans (hay.trans hyc)))
  have hSlope := lastWordLateHeightSlope_decreases h₀ hxs hsa hay hyc hcd hα hβ
  change J < (c - 0) * (1 - H y / H c) / (c - y) at hSlope
  have hM := F.late_jet
  dsimp only at hM
  have h := lastWord_late_cross_charge_of_motion hc hyc hcd hde hez hzf (hH hay)
    (hH (hay.trans hyc)) hJ hK hSlope.le hgate hmove (by simpa only [sub_zero] using hM)
  simpa only [sub_zero] using h

/-- If the late physical price pays the actual ordinary derivative
allowance, the strict chord rules out the original two contacts. -/
theorem LastWordPhysicalChargeReadout.contradiction_of_late_margin {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {u v α β : ℝ} {V : ℝ[X]} (F : LastWordPhysicalChargeReadout p x u v α β V)
    (hx : StrictMono x) (hb : 0 < x 2) (hub : u < x 2) (hcv : x 3 < v)
    {K : ℝ} :
    let c := x 3
    let P := c * (c - α) / lastWordLateDistanceSq α β c
    let j := c * V.derivative.eval c / V.eval c
    (1 + j) / 2 ≤ K + P →
      K + P - (1 + j) / 2 + c * (c - p 1) / ((x 4 - c) * (x 5 - c)) < c * F.late →
      p 1 < c → False := by
  let c := x 3
  let P := c * (c - α) / lastWordLateDistanceSq α β c
  let j := c * V.derivative.eval c / V.eval c
  change (1 + j) / 2 ≤ K + P →
    K + P - (1 + j) / 2 + c * (c - p 1) / ((x 4 - c) * (x 5 - c)) < c * F.late →
    p 1 < c → False
  intro hK hLate hyc
  have hbc : x 2 < c := hx (by decide)
  have hc := hb.trans hbc
  have hQb : 0 < lastWordOddWindow u v (x 2) :=
    mul_pos (sub_pos.mpr hub) (sub_pos.mpr (hbc.trans hcv))
  have hQc : 0 < lastWordOddWindow u v c :=
    mul_pos (sub_pos.mpr (hub.trans hbc)) (sub_pos.mpr hcv)
  have hCross : 0 < c * (c - p 1) / ((x 4 - c) * (x 5 - c)) :=
    div_pos (mul_pos hc (sub_pos.mpr hyc)) (mul_pos (sub_pos.mpr (hx (by decide)))
      (sub_pos.mpr (hx (by decide))))
  have h : 0 < c * F.late := by linarith only [hK, hCross, hLate]
  have hcLate := pos_of_mul_pos_right h hc.le
  exact F.chord.not_gt (add_pos (mul_pos hQb F.early_pos) (mul_pos hQc hcLate))

end SPR.N7
