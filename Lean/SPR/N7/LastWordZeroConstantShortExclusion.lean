import SPR.N7.LastWordFlatChargeBridge
import SPR.N7.LastWordZeroConstantShortChart

/-!
# The full short subcase of the actual zero-constant width

The same normalized chart returns to the actual physical contact
charges. A paid short-window secant and the physical angular fee
bound the derivative allowance of every cubic ordinary odd width.
-/

namespace SPR.N7

open Polynomial

/-- The chart's physical coordinate is the inverse of its one
normalized flat frequency, with the actual common positive scale. -/
theorem lastWord_flat_chart_inverse {l T x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    lastWordLatePhysical (l * (T ^ 2 + 4)) T (lastWordFlatFrequency T (x / l)) = x := by
  have h := lastWordPhysicalFrequency_flat (T := T) (div_pos hx hl)
  change (T ^ 2 + 4) / (T - lastWordFlatFrequency T (x / l)) = x / l at h
  unfold lastWordLatePhysical
  rw [mul_div_assoc, h, mul_div_cancel₀ _ hl.ne']

/-- The short zero-constant source cannot carry both actual upper
contacts, even when the ordinary odd width is genuinely cubic. -/
theorem LastWordZeroConstantFactor.reject_short {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {C : LastWordZeroConstantChart p x} (F : LastWordZeroConstantFactor C)
    {u v : ℝ} {V : ℝ[X]}
    (A : LastWordPhysicalChargeReadout p x u v (C.scale * C.center) (2 * C.scale) V)
    (hp : StrictMono p) (hx : StrictMono x) (hp₀ : 0 < p 0) (hx₀ : 0 < x 0)
    (hps : p 0 < x 0) (hay : x 1 < p 1) (hyc : p 1 < x 3) (hpd : p 1 < x 4)
    (hez : x 5 < p 2) (hzf : p 2 < x 6) (hub : u < x 2) (hcv : x 3 < v)
    (hVd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i) (hVc : 0 < V.eval (x 3))
    (hmove :
      let S (t : ℝ) := √(C.amp ^ 2 * lastWordLateDistanceSq (C.scale * C.center) (2 * C.scale) t)
      let l := S (p 0) + ((S (p 1) - S (p 0)) / (p 1 - p 0)) * (x 4 - p 0)
      let j := ((S (p 2) - S (p 1)) / (p 2 - p 1) - (S (p 1) - S (p 0)) / (p 1 - p 0)) /
        (p 2 - p 0)
      0 < l → ∀ t ∈ Set.Ioo (p 1) (x 4),
        (x 4 - p 1) * (j * (x 4 - p 0) * (p 2 - x 4) / l) ≤ x 4 - t → t < x 3) :
    lastWordFlatFrequency C.center (x 4 / C.scale) ≤
      lastWordFlatPole C.center (p 0 / C.scale) + lastWordFlatPole C.center (p 1 / C.scale) → False := by
  intro hShort
  let T := C.center
  let l := C.scale
  let m := l * (T ^ 2 + 4)
  let κ := C.amp ^ 2
  let q (i : Fin 3) := lastWordFlatFrequency T (p i / l)
  let t (i : Fin 7) := lastWordFlatFrequency T (x i / l)
  let Q := lastWordLatePhysical m T
  have hl : 0 < l := C.scale_pos
  have hm : 0 < m := by unfold m; positivity
  have hκ : 0 < κ := sq_pos_of_pos C.amp_pos
  have hpPos (i : Fin 3) : 0 < p i := hp₀.trans_le (hp.monotone (Fin.zero_le i))
  have hxPos (i : Fin 7) : 0 < x i := hx₀.trans_le (hx.monotone (Fin.zero_le i))
  have hpInv (i : Fin 3) : Q (q i) = p i := lastWord_flat_chart_inverse hl (hpPos i)
  have hxInv (i : Fin 7) : Q (t i) = x i := lastWord_flat_chart_inverse hl (hxPos i)
  have hα : lastWordLatePhysicalCenter m T 1 = l * T := by
    unfold lastWordLatePhysicalCenter m
    norm_num
    field_simp [(show 0 < T ^ 2 + 4 by positivity).ne']
  have hβ : lastWordLatePhysicalRadius m T 1 = 2 * l := by
    unfold lastWordLatePhysicalRadius m
    rw [Real.sqrt_one, mul_one]
    norm_num
    field_simp [(show 0 < T ^ 2 + 4 by positivity).ne'] <;> ring
  have A' : LastWordPhysicalChargeReadout (fun i ↦ Q (q i)) (fun i ↦ Q (t i)) u v
      (lastWordLatePhysicalCenter m T 1) (lastWordLatePhysicalRadius m T 1) V := by
    rw [show (fun i ↦ Q (q i)) = p from funext hpInv, show (fun i ↦ Q (t i)) = x from funext hxInv,
      hα, hβ]
    exact A
  have hf {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      lastWordFlatFrequency T (a / l) < lastWordFlatFrequency T (b / l) :=
    lastWordFlatFrequency_strictMonoOn T (div_pos ha hl) (div_pos (ha.trans hab) hl)
      (div_lt_div_of_pos_right hab hl)
  have hq : StrictMono q := fun i _ hij ↦ hf (hpPos i) (hp hij)
  have ht : StrictMono t := fun i _ hij ↦ hf (hxPos i) (hx hij)
  have hpst : q 0 < t 0 := hf hp₀ hps
  have hayt : t 1 < q 1 := hf (hxPos 1) hay
  have hyct : q 1 < t 3 := hf (hpPos 1) hyc
  have hpd' : q 1 < t 4 := hf (hpPos 1) hpd
  have hezt : t 5 < q 2 := hf (hxPos 5) hez
  have hzft : q 2 < t 6 := hf (hpPos 2) hzf
  have hfT : t 6 < T := lastWordFlatFrequency_lt (div_pos (hxPos 6) hl)
  obtain ⟨hs, hL, hJ, hFee⟩ := F.flat_short_fee hp hx hp₀ hx₀ hps hay hpd hez hShort
  have hdz := (ht (by decide : (4 : Fin 7) < 5)).trans hezt
  have hCost := lastWord_flat_short_motion hpd' hdz (hzft.trans hfT) hJ.le hFee
  let S := lastWordFlatAmplitude
  let L := S (q 0) + ((S (q 1) - S (q 0)) / (q 1 - q 0)) * (t 4 - q 0)
  let j := ((S (q 2) - S (q 1)) / (q 2 - q 1) - (S (q 1) - S (q 0)) / (q 1 - q 0)) / (q 2 - q 0)
  let J := j * (t 4 - q 0) * (t 4 - q 1) / L
  have hL' : 0 < L := hL
  have hFeeCut : j * (t 4 - q 0) * (q 2 - t 4) * (T - q 1) / (L * (T - t 4)) =
      J * (q 2 - t 4) * (T - q 1) / ((t 4 - q 1) * (T - t 4)) := by
    unfold J
    field_simp [hL'.ne', (sub_pos.mpr hpd').ne', (sub_pos.mpr (hdz.trans (hzft.trans hfT))).ne'] <;> ring
  have hBridge := lastWord_flat_late_margin A' hm (by norm_num : (0 : ℝ) < 1) hκ zero_le_one
    hq ht hs hpst hayt hyct hezt hzft hfT
  have hLate := hBridge (by
      dsimp only
      have hpRead (i : Fin 3) : lastWordLatePhysical m T (q i) = p i := hpInv i
      have hxRead (i : Fin 7) : lastWordLatePhysical m T (t i) = x i := hxInv i
      simpa only [hpRead, hxRead, hα, hβ] using hmove)
    (by simpa only [S, lastWordFlatAmplitude, mul_one] using hL') hCost.1 (by
      dsimp only
      rw [one_mul]
      simp only [mul_one]
      change min 1 (j * (t 4 - q 0) * (q 2 - t 4) * (T - q 1) / (L * (T - t 4))) ≤ _
      rw [hFeeCut]
      exact hCost.2)
  have hQx : StrictMono (fun i ↦ Q (t i)) := by simpa only [hxInv] using hx
  have hcT : t 3 < T := (ht (by decide : (3 : Fin 7) < 6)).trans hfT
  have hAngle := lastWordLatePhysical_angle (h := (1 : ℝ)) hm (by norm_num) hcT
  have htc : 0 < t 3 := hs.trans (ht (by decide : (0 : Fin 7) < 3))
  have hPA : 1 ≤ 1 + lastWordFlatAngleIncrement T 1 (t 3) := by
    unfold lastWordFlatAngleIncrement
    have h := div_nonneg (mul_nonneg (sub_pos.mpr hcT).le htc.le)
      (show 0 ≤ (t 3) ^ 2 + 4 * (1 : ℝ) by positivity)
    linarith only [h]
  have hj := (lastWord_odd_width_order hV hVd (hxPos 3) hVc).2
  apply A'.contradiction_of_late_margin hQx (by rw [hxInv]; exact hxPos 2)
    (by simpa only [hxInv] using hub) (by simpa only [hxInv] using hcv) (K := 1)
  · rw [hAngle, hxInv 3]
    norm_num at hj ⊢
    linarith only [hj, hPA]
  · rw [hAngle]
    exact hLate
  · simpa only [hpInv, hxInv] using hyc

end SPR.N7
