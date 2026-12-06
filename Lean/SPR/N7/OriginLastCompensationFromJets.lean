import SPR.N7.LastWordPhysicalChargeGate
import SPR.N7.OriginLastWidthCurve
import SPR.N7.OriginLastCompensatedProduct

/-!
# The actual cubic odd width pays a strict early contact fee

The original two jets and the strict weighted chord constrain the
upper contact's late distance. Both the early allowance and the
mixed term come from the same original odd width.
-/

namespace SPR.N7

open Polynomial

/-- The original cubic logarithmic order and exact jets imply both
necessary late-window bounds of the reflected word. -/
theorem LastWordPhysicalChargeReadout.origin_compensation {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {u v α β : ℝ} {V : ℝ[X]} (F : LastWordPhysicalChargeReadout p x u v α β V)
    (hx : StrictMono x) (hs : 0 < x 0) (hby : x 2 < p 1) (hyc : p 1 < x 3)
    (hub : u < x 2) (hcv : x 3 < v)
    (hVd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i)
    (hVb : 0 < V.eval (x 2)) (hVc : 0 < V.eval (x 3))
    {K : ℝ} (hK : 0 ≤ K) :
    let s := x 0
    let a := x 1
    let b := x 2
    let y := p 1
    let c := x 3
    let d := x 4
    let e := x 5
    let P := c * (c - α) / lastWordLateDistanceSq α β c
    let j := c * V.derivative.eval c / V.eval c
    let Qb := lastWordOddWindow u v b
    let Qc := lastWordOddWindow u v c
    let E := c * F.early / (Qc / Qb)
    let δ := j - 2
    let g := (y - a) / (d - y)
    let B := y / (e - y)
    let τ := (c - y) / (d - y)
    3 / 2 ≤ K + P →
    K + P - (1 + j) / 2 + c * (c - y) / ((d - c) * (e - c)) < c * F.late →
    0 < δ ∧ δ ≤ 1 ∧ δ * ((d - y) / (d - c)) * ((y - a) / (c - a)) < E ∧
      E + c * F.late < 0 ∧ 2 * (d - y) * (y - a) < (d - c) * (c - a) ∧
      3 + 2 * Real.sqrt 2 < (d - y) / (y - a) ∧ g / (g + τ) + (B + 1 / 2) * τ < 1 / 2 := by
  let s := x 0
  let a := x 1
  let b := x 2
  let y := p 1
  let c := x 3
  let d := x 4
  let e := x 5
  let f := x 6
  let P := c * (c - α) / lastWordLateDistanceSq α β c
  let j := c * V.derivative.eval c / V.eval c
  let Qb := lastWordOddWindow u v b
  let Qc := lastWordOddWindow u v c
  let R := Qc / Qb
  let E := c * F.early / R
  let δ := j - 2
  let g := (y - a) / (d - y)
  let B := y / (e - y)
  let τ := (c - y) / (d - y)
  let X := c * (c - y) / ((d - c) * (e - c))
  change 3 / 2 ≤ K + P → K + P - (1 + j) / 2 + X < c * F.late →
    0 < δ ∧ δ ≤ 1 ∧ δ * ((d - y) / (d - c)) * ((y - a) / (c - a)) < E ∧
      E + c * F.late < 0 ∧ 2 * (d - y) * (y - a) < (d - c) * (c - a) ∧
      3 + 2 * Real.sqrt 2 < (d - y) / (y - a) ∧ g / (g + τ) + (B + 1 / 2) * τ < 1 / 2
  intro hAngle hLate
  have hsa : s < a := hx (by decide)
  have hab : a < b := hx (by decide)
  have hbc : b < c := hx (by decide)
  have hcd : c < d := hx (by decide)
  have hde : d < e := hx (by decide)
  have hbf : b < f := hx (by decide)
  have hb := hs.trans (hsa.trans hab)
  have hc := hb.trans hbc
  have hqb : 0 < Qb := mul_pos (sub_pos.mpr hub) (sub_pos.mpr (hbc.trans hcv))
  have hqc : 0 < Qc := mul_pos (sub_pos.mpr (hub.trans hbc)) (sub_pos.mpr hcv)
  have hR : 0 < R := div_pos hqc hqb
  have hChord : Qb * F.early + Qc * F.late < 0 := F.chord
  have hMc : F.late < 0 := by
    by_contra! hn
    exact hChord.not_ge (add_nonneg (mul_nonneg hqb.le F.early_pos.le) (mul_nonneg hqc.le hn))
  have hneg := mul_neg_of_pos_of_neg hc hMc
  have hX : 0 < X := div_pos (mul_pos hc (sub_pos.mpr hyc))
    (mul_pos (sub_pos.mpr hcd) (sub_pos.mpr (hcd.trans hde)))
  have hδ : 0 < δ := by unfold δ; linarith only [hAngle, hLate, hneg, hX]
  have hδ₁ : δ ≤ 1 := by
    unfold δ j
    linarith only [(lastWord_odd_width_order hV hVd hc hVc).2]
  have hLate' : -(δ / 2) + X < c * F.late := by unfold δ; linarith only [hAngle, hLate]
  have hSlopeB := F.early_slope
  have hS_c : lastWordOddWindowSlope u v c / (2 * Qc) < -1 / (d - c) - 1 / (e - c) := by
    have h := F.late_slope
    change lastWordOddWindowSlope u v c / (2 * Qc) =
      -1 / (d - c) - 1 / (e - c) + (c - α) / lastWordLateDistanceSq α β c - (1 + j) / (2 * c) at h
    let B := (c - α) / lastWordLateDistanceSq α β c
    have hP' : P = c * B := by unfold P B; rw [mul_div_assoc]
    have he : c * (B - (1 + j) / (2 * c)) = P - (1 + j) / 2 := by
      rw [hP', mul_sub]
      have he : c * ((1 + j) / (2 * c)) = (1 + j) / 2 := by field_simp [hc.ne']
      rw [he]
    have hp : P - (1 + j) / 2 < 0 := by linarith only [hK, hLate, hneg, hX]
    have hn : B - (1 + j) / (2 * c) < 0 := neg_of_mul_neg_right (he.symm ▸ hp) hc.le
    linarith only [h, hn]
  have hCurve := originLast_width_curve (hsa.trans hab) hab hby hyc hcd hde hub hcv hSlopeB hS_c
  let t := c - b
  let A := (b - a) / t
  let S := (b - s) / t
  let U := (y - b) / t
  let D := (d - y) / (d - c)
  have ht := sub_pos.mpr hbc
  have hA : 0 < A := div_pos (sub_pos.mpr hab) ht
  have hAS : A < S := div_lt_div_of_pos_right (sub_lt_sub_left hsa b) ht
  have hU : 0 < U := div_pos (sub_pos.mpr hby) ht
  have hD : 0 < D := div_pos (sub_pos.mpr (hyc.trans hcd)) (sub_pos.mpr hcd)
  have hroot : S + 1 < c / t := by
    apply (lt_div_iff₀ ht).mpr
    have he : (S + 1) * t = c - s := by
      unfold S t
      field_simp [ht.ne']
      ring
    rw [he]
    linarith only [hs]
  have hjoint := reversed_oddWidth_logDerivative_charge hVd hV hb hbc.le hVb hVc
  change 4 * δ ≤ c / b * (1 + b * V.derivative.eval b / V.eval b) at hjoint
  have hjoint' : 2 * δ / c ≤ (1 + b * V.derivative.eval b / V.eval b) / (2 * b) := by
    have h := mul_le_mul_of_nonneg_right hjoint (inv_nonneg.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hc).le)
    have he : c / b * (1 + b * V.derivative.eval b / V.eval b) * (2 * c)⁻¹ =
        (1 + b * V.derivative.eval b / V.eval b) / (2 * b) := by
      field_simp [hb.ne', hc.ne']
    rw [he, ← div_eq_mul_inv] at h
    have h' : 4 * δ / (2 * c) = 2 * δ / c := by ring
    rwa [h'] at h
  have hUterm : U / (A * S * t) = (y - b) / ((b - a) * (b - s)) := by
    unfold U A S
    have htn : t ≠ 0 := ht.ne'
    field_simp [htn, (sub_pos.mpr hab).ne', (sub_pos.mpr (hsa.trans hab)).ne']
  have hEarly : U / (A * S * t) + 2 * δ / c < F.early := by
    have h := F.early_jet
    rw [hUterm]
    linarith only [h, hjoint', div_pos zero_lt_one (sub_pos.mpr hbf)]
  have hFee := originLast_early_charge hA hAS hU hδ hδ₁ hD hR hc ht hroot hCurve hEarly
  have hRatio : (U + A) / (1 + A) = (y - a) / (c - a) := by
    have huA : U + A = (y - a) / t := by unfold U A; rw [← add_div]; congr 1; ring
    have hAa : 1 + A = (c - a) / t := by
      unfold A
      rw [show c - a = t + (b - a) by unfold t; ring, add_div, div_self ht.ne']
    rw [huA, hAa, div_div_div_cancel_right₀ ht.ne']
  rw [hRatio] at hFee
  have hsum : E + c * F.late < 0 := by
    have h := mul_neg_of_pos_of_neg (div_pos hc hqc) hChord
    have he : c / Qc * (Qb * F.early + Qc * F.late) = E + c * F.late := by
      unfold E R
      field_simp [hqb.ne', hqc.ne']
    rwa [he] at h
  have hLate₀ : -(δ / 2) < c * F.late := by linarith only [hLate', hX]
  obtain ⟨hGap, hRatioGap⟩ := originLast_upper_cross_gap (hab.trans hby) hyc hcd hδ hFee hLate₀ hsum
  have hComp := originLast_compensated_product_of_charges (o := (0 : ℝ)) (hb.trans hby) (hab.trans hby) hyc hcd hde
    hδ hδ₁ hFee (by simpa only [sub_zero, neg_div] using hLate'.le) hsum
  exact ⟨hδ, hδ₁, hFee, hsum, hGap, hRatioGap, by simpa only [sub_zero] using hComp⟩

end SPR.N7
