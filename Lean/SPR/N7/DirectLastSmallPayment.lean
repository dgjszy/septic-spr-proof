import SPR.N7.DirectLastFlatHeadGeometry
import SPR.N7.DirectLastFirstPoleReadout
import SPR.N7.DirectLastSmallActualReturn
import SPR.N7.DirectLastSmallShortPayment
import SPR.N7.DirectLastSmallLongPayment

/-!
# The two late windows on the actual small-origin width

The genuine quadratic early window determines the two middle
thresholds. On the short interval the half-secant pays the bill.
On the long interval the true pair of filled late readings and the
first height enter the full normalized fee.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- A genuinely small origin on the original width branch yields a
paid flat chart at some positive common frequency scale. -/
theorem DirectLastNormalizedChart.flat_small_payment {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q)
    (hb : b.natDegree ≤ 7)
    (hh₁ : lastWordCayleyCoordinate N.center 0 < 1 / 2)
    (hP : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
      lastWordCayleyCoordinate N.center (Q.p 1 / N.scale) < 13 / 2)
    (hyc : Q.p 1 < Q.x 3)
    (hFirst : lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) < 1)
    (hEarly : let s := Q.x 0 / N.scale - N.center
      let u := lastWordCayleyCoordinate N.center (Q.p 0 / N.scale)
      let v := lastWordCayleyCoordinate N.center (Q.p 1 / N.scale)
      s ^ 2 - (u + v) * s + 2 * (1 + u * v) < 0 ∧ 2 * u < s)
    (hFilled : let u (i : Fin 3) := lastWordFlatPole N.center (Q.p i / N.scale)
      let t (i : Fin 7) := lastWordFlatFrequency N.center (Q.x i / N.scale)
      ∃ g > 0, directFilledQuadratic (u 0) (u 1) (u 2) g (t 4) = 0 ∧
        directFilledQuadratic (u 0) (u 1) (u 2) g (t 5) ≤ 0) :
    ∃ l > 0, ∃ A ≥ 0,
      let p (i : Fin 3) := lastWordLongNode N.center N.scale l (Q.p i)
      let t (i : Fin 7) := lastWordLongNode N.center N.scale l (Q.x i)
      LastWordLongPayment p t (N.center / l) (1 / l ^ 2) A ∧
        3 / 2 ≤ A + (1 + lastWordFlatAngleIncrement (N.center / l) (1 / l ^ 2) (t 3)) := by
  let A := N.center
  let h := lastWordCayleyCoordinate A 0
  let q (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
  let u (i : Fin 3) := lastWordFlatPole A (Q.p i / N.scale)
  let a (i : Fin 7) := lastWordFlatFrequency A (Q.x i / N.scale)
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hh₀ : h < 1 := hh₁.trans (by norm_num)
  have hp₀ (i : Fin 3) : 0 < Q.p i := Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))
  have hp (i : Fin 3) : 0 < Q.p i / N.scale := div_pos (hp₀ i) N.scale_pos
  have hG (i : Fin 3) : h < q i ∧ 0 < u i ∧ u i < h⁻¹ ∧
      u i = directCayley h (q i) ∧ lastWordFlatFrequency A (Q.p i / N.scale) = u i - (u i)⁻¹ :=
    directLast_flat_pole_geometry (hp i)
  have hu (i : Fin 3) : 0 < u i := (hG i).2.1
  have hOrd : StrictMono u := by
    intro i j hij
    apply lastWordCayleyCoordinate_strictMono 0
    exact lastWordFlatFrequency_strictMonoOn A (hp i) (hp j)
      (div_lt_div_of_pos_right (Q.p_order hij) N.scale_pos)
  have hu₁ := hOrd (by decide : (0 : Fin 3) < 1)
  have hu₂ := hOrd (by decide : (1 : Fin 3) < 2)
  have hRead (i : Fin 3) {l : ℝ} :
      lastWordLongNode A N.scale l (Q.p i) = (u i - (u i)⁻¹) / l :=
    congrArg (· / l) (hG i).2.2.2.2
  have hpOrd {l : ℝ} (hl : 0 < l) : StrictMono (fun i ↦ lastWordLongNode A N.scale l (Q.x i)) :=
    fun i _ hi ↦ N.flat_order hl (Q.x_pos i) (Q.x_order hi)
  have hx {l : ℝ} (hl : 0 < l) := N.flat_order hl (hp₀ 0) Q.p_first
  have hy {l : ℝ} (hl : 0 < l) := N.flat_order hl (Q.x_pos 1) Q.first_p
  have hc {l : ℝ} (hl : 0 < l) := N.flat_order hl (hp₀ 1) hyc
  have hz {l : ℝ} (hl : 0 < l) := N.flat_order hl (Q.x_pos 5) Q.second_p
  have hf {l : ℝ} (hl : 0 < l) := N.flat_order hl (hp₀ 2) Q.p_last
  have hT {l : ℝ} (hl : 0 < l) := N.flat_cutoff hl (Q.x_pos 6)
  obtain ⟨hv, hSum⟩ := N.flat_middle_window hh₁ hEarly
  by_cases hShort : a 4 ≤ u 0 + u 1
  · obtain ⟨r, hr, hX, hY⟩ := N.flat_signed_products hb (l := 1) zero_lt_one
    have hSame (i : Fin 7) : lastWordLongNode A N.scale 1 (Q.x i) = a i := by
      unfold lastWordLongNode a
      rw [div_one]
    have hp₁ (i : Fin 3) : lastWordLongNode A N.scale 1 (Q.p i) = u i - (u i)⁻¹ := by
      rw [hRead, div_one]
    have hPaid := directLast_small_short_payment (T := A / 1) (h := h)
      (p := fun i ↦ lastWordLongNode A N.scale 1 (Q.p i))
      (hu 0) hu₁ hu₂ hv.le hh (hG 2).2.2.1 hSum.le (hp₁ 0) (hp₁ 1) (hp₁ 2)
      (hpOrd zero_lt_one) (hx zero_lt_one) (hy zero_lt_one) (hc zero_lt_one)
      (hz zero_lt_one) (hf zero_lt_one) (hT zero_lt_one) (by rwa [hSame]) hr
      (by simpa only [one_pow, div_one, mul_one, lastWordFlatAmplitude] using hX)
      (by simpa only [one_pow, div_one, mul_one, lastWordFlatAmplitude] using hY)
    refine ⟨1, zero_lt_one, 1 / 2, by norm_num, ?_⟩
    simpa only [one_pow, div_one] using hPaid
  let l := √(1 + u 0 * u 1)
  let t (i : Fin 7) := lastWordLongNode A N.scale l (Q.x i)
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity [hu 0, hu 1])
  have ht (i : Fin 7) : t i * l = a i := by
    unfold t lastWordLongNode a
    exact div_mul_cancel₀ _ hl.ne'
  have huRaw := hFirst
  change q 0 < 1 at huRaw
  have hFirst : u 0 < (1 - h) / (1 + h) := by
    rw [(hG 0).2.2.2.1]
    unfold directCayley
    apply (div_lt_div_iff₀ (by positivity [(hh.trans (hG 0).1)]) (by positivity)).mpr
    nlinarith only [mul_pos (sub_pos.mpr huRaw) (show 0 < 1 + h ^ 2 by positivity)]
  have hProd : u 0 * u 1 < 13 / 2 := by
    have bound (i : Fin 3) : u i < q i := by
      rw [(hG i).2.2.2.1]
      unfold directCayley
      have hq := hh.trans (hG i).1
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [mul_pos hh (show 0 < 1 + (q i) ^ 2 by positivity)]
    exact (mul_lt_mul (bound 0) (bound 1).le (hu 1) (hh.trans (hG 0).1).le).trans hP
  obtain ⟨g, hg, hD, hE⟩ := hFilled
  change directFilledQuadratic (u 0) (u 1) (u 2) g (a 4) = 0 at hD
  change directFilledQuadratic (u 0) (u 1) (u 2) g (a 5) ≤ 0 at hE
  have hAc := directLast_endpoint_readout A
  have hEarly := hEarly.2
  change 2 * q 0 < Q.x 0 / N.scale - A at hEarly
  have hRaw := directLast_first_head_bound hh hh₀ (hG 0).1 hEarly (hu 2) (hG 2).2.2.1
  change 2 * directCayley h (q 0) - 2 * (1 + (directCayley h (q 0)) ^ 2) /
    (u 2 + directCayley h (q 0)) < directLastRelativeFrequency (directPhysicalEndpoint h)
      (Q.x 0 / N.scale - A) at hRaw
  rw [← (hG 0).2.2.2.1, ← hAc, ← directLast_flat_relative (div_pos (Q.x_pos 0) N.scale_pos)] at hRaw
  have hHeight := N.flat_first_height
  obtain ⟨r, hr, hX, hY⟩ := N.flat_signed_products hb hl
  obtain ⟨K₀, hK₀, hPaid⟩ := directLast_small_long_payment (t := t) (g := g)
    (p := fun i ↦ lastWordLongNode A N.scale l (Q.p i))
    (hu 0) hu₁ hu₂ hh hh₀ hFirst hv hSum hProd hg.le (hpOrd hl) (hx hl) (hy hl) (hc hl)
    (hf hl) (hT hl) hr (hRead 0) (hRead 1) (hRead 2)
    (by rw [ht 4]; exact lt_of_not_ge hShort)
    (by rwa [ht 4]) (by rwa [ht 5]) (by rwa [ht 0]) (by rw [ht 0]; exact hHeight) hX hY
  exact ⟨l, hl, K₀, hK₀.le, hPaid⟩

end SPR.N7
